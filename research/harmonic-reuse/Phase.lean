import Harmonic

namespace Erdos460.HarmonicReuse

/-- The first hit a predicts the unique endpoint residue permitting
a second hit at a + 2*p. -/
def phase (p a : Nat) := (a+p)%3

private theorem avoid {n p a : Nat} (hp : 5 ≤ p) (h : Hit n p a) :
    n%3 ≠ a%3 := by
  intro eq
  have := h.1
  have hd : 3 ∣ n-a := by omega
  have := h.2.2.2.2 3 (by decide) hd
  omega

private theorem unit_three {n p a : Nat} (hp : 5 ≤ p) (h : Hit n p a) :
    p%3 ≠ 0 := by
  intro e
  have hd := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero e) h.2.2.2.1
  have := h.2.2.2.2 3 (by decide) hd
  omega

theorem short_phase {n p a : Nat} (hp : 5 ≤ p)
    (ha : Hit n p a) (hb : Hit n p (a+2*p)) : n%3 = phase p a := by
  have h := avoid hp ha
  have k := avoid hp hb
  have u := unit_three hp ha
  unfold phase
  rw [Nat.add_mod, Nat.mul_mod 2 p 3] at k
  rw [Nat.add_mod]
  have ra : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
  have rp : p%3 = 1 ∨ p%3 = 2 := by omega
  rcases ra with e|e|e <;> rcases rp with f|f <;>
    rw [e,f] at k ⊢ <;> omega

/-- Missing the common endpoint phase excludes the entire open gap
below 4p. The lower endpoint is the actual first hit. -/
theorem delayed_gap {n p a b : Nat} (hp : 5 ≤ p) (ha : Hit n p a)
    (hb : Hit n p b) (ab : a < b) (bad : n%3 ≠ phase p a) :
    a + 4*p ≤ b := by
  obtain ⟨u,hu⟩ := ha.2.2.2.1
  obtain ⟨v,hv⟩ := hb.2.2.2.1
  have odd : ∀ x t : Nat, Hit n p t → n-t = p*x → x%2 ≠ 0 := by
    intro x t hit e he
    have hd : 2 ∣ n-t := by
      rw [e]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero he) p
    have := hit.2.2.2.2 2 (by decide) hd
    omega
  have ou := odd u a ha hu
  have ov := odd v b hb hv
  have bn := hb.1
  have vu : v < u := by
    apply Nat.lt_of_not_ge
    intro e
    have := Nat.mul_le_mul_left p e
    omega
  have ne : u ≠ v+2 := by
    intro e
    rw [e, Nat.mul_add, Nat.mul_comm p 2] at hu
    have eq : b = a+2*p := by omega
    rw [eq] at hb
    exact bad (short_phase hp ha hb)
  have h := Nat.mul_le_mul_left p (show v+4 ≤ u by omega)
  rw [Nat.mul_add, Nat.mul_comm p 4] at h
  omega

/-- The two alternating lower bounds evolve separately. -/
def tracks (p x y : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => x :: tracks p y (x+6*p) k

theorem track_bound {n p x y : Nat} (hp : 5 ≤ p) (hx : 0 < x) (hy : 0 < y)
    (xs : List Nat) (inc : xs.Pairwise (· < ·)) (ok : ∀ a ∈ xs, Hit n p a)
    (one : ∀ a ∈ xs, x ≤ a) (two : ∀ b ∈ xs.tail, y ≤ b) :
    mass xs ≤ mass (tracks p x y xs.length) := by
  induction xs generalizing x y with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp inc
    have low := one a (by simp)
    have ha := ok a (by simp)
    have tail : ∀ b ∈ xs, Hit n p b := fun b hb => ok b (by simp [hb])
    have next : ∀ c ∈ xs.tail, x+6*p ≤ c := by
      intro c hc
      cases xs with
      | nil => simp at hc
      | cons b bs =>
        change c ∈ bs at hc
        have bc := (List.pairwise_cons.mp rest).1 c hc
        have h := triple_gap hp ha (tail b (by simp)) (tail c (by simp [hc]))
          (first b (by simp)) bc
        omega
    have t := ih hy (show 0 < x+6*p by omega) rest tail two next
    change 1 / (a : Rat) + mass xs ≤ 1 / (x : Rat) + mass (tracks p y (x+6*p) xs.length)
    have oneHit : ∀ z ∈ [a], x ≤ z ∧ Hit n p z := by
      intro z hz
      have e : z = a := List.mem_singleton.mp hz
      exact e.symm ▸ (show x ≤ a ∧ Hit n p a from ⟨low,ha⟩)
    have h := harmonic_cap hp hx [a] (by simp) oneHit
    change 1 / (a : Rat) + 0 ≤ 1 / (x : Rat) + 0 at h
    exact Rat.le_trans (Rat.add_le_add_right.mpr (Rat.add_le_add_right.mp h))
      (Rat.add_le_add_left.mpr t)

def delayed (p a k : Nat) := mass (tracks p a (a+4*p) k)

theorem delayed_bound {n p a : Nat} {xs : List Nat} (hp : 5 ≤ p)
    (inc : (a :: xs).Pairwise (· < ·)) (ok : ∀ t ∈ a :: xs, Hit n p t)
    (bad : n%3 ≠ phase p a) : mass (a :: xs) ≤ delayed p a (xs.length+1) := by
  have ha := ok a (by simp)
  have ap := ha.2.1
  have first := (List.pairwise_cons.mp inc).1
  refine track_bound (x := a) (y := a+4*p) (n := n) hp (by omega) (by omega) (a :: xs) inc ok ?_ ?_
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (first t h)
  · intro t ht
    exact delayed_gap hp ha (ok t (List.mem_cons.mpr (.inr ht))) (first t ht) bad

/-- Incompatible packets cannot both retain the short second track. -/
theorem incompatible {n p q a b : Nat} {xs ys : List Nat}
    (hp : 5 ≤ p) (hq : 5 ≤ q)
    (ix : (a :: xs).Pairwise (· < ·)) (iy : (b :: ys).Pairwise (· < ·))
    (ox : ∀ t ∈ a :: xs, Hit n p t) (oy : ∀ t ∈ b :: ys, Hit n q t)
    (diff : phase p a ≠ phase q b) :
    mass (a :: xs) ≤ delayed p a (xs.length+1) ∨
    mass (b :: ys) ≤ delayed q b (ys.length+1) := by
  by_cases e : n%3 = phase p a
  · exact Or.inr (delayed_bound hq iy oy (e.symm ▸ diff : n%3 ≠ phase q b))
  · exact Or.inl (delayed_bound hp ix ox e)

structure Packet (n : Nat) where
  p : Nat
  a : Nat
  rest : List Nat
  large : 5 ≤ p
  inc : (a :: rest).Pairwise (· < ·)
  valid : ∀ t ∈ a :: rest, Hit n p t

def Packet.cap {n : Nat} (s : Packet n) (r : Nat) : Rat :=
  if r = phase s.p s.a then mass (slots s.p s.a (s.rest.length+1))
  else delayed s.p s.a (s.rest.length+1)

def total {n : Nat} (f : Packet n → Rat) : List (Packet n) → Rat
  | [] => 0
  | s :: ss => f s + total f ss

/-- All fibres use one residue, including across different divisors. -/
theorem joint_cap {n : Nat} (ss : List (Packet n)) :
    total (fun s => mass (s.a :: s.rest)) ss ≤ total (fun s => s.cap (n%3)) ss := by
  induction ss with
  | nil => exact Rat.le_refl
  | cons s ss ih =>
    have h : mass (s.a :: s.rest) ≤ s.cap (n%3) := by
      unfold Packet.cap
      split
      · have sp := (s.valid s.a (by simp)).2.1
        have hp := s.large
        refine harmonic_cap (n := n) hp (show 0 < s.a by omega)
          (s.a :: s.rest) s.inc ?_
        intro t ht
        refine ⟨?_,s.valid t ht⟩
        rcases List.mem_cons.mp ht with e|e
        · exact Nat.le_of_eq e.symm
        · exact Nat.le_of_lt ((List.pairwise_cons.mp s.inc).1 t e)
      · rename_i bad
        exact delayed_bound s.large s.inc s.valid bad
    simp only [total]
    exact Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr ih)

private theorem delayed_five (j k : Nat) :
    let xs := tracks 5 (30*j+5) (30*j+25) k
    xs.length = k ∧ xs.Pairwise (· < ·) ∧
      ∀ a ∈ xs, 30*j+5 ≤ a ∧ a < 30*(j+k+1) ∧ (a%30 = 5 ∨ a%30 = 25) := by
  dsimp only
  match k with
  | 0 => simp [tracks]
  | 1 => simp [tracks]; omega
  | k+2 =>
    rw [tracks, tracks, show 30*j+5+6*5 = 30*(j+1)+5 by omega,
      show 30*j+25+6*5 = 30*(j+1)+25 by omega]
    obtain ⟨len,inc,bound⟩ := delayed_five (j+1) k
    refine ⟨by simp [len], List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,inc⟩⟩, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · omega
      · have := bound a ha; omega
    · intro a ha
      have := bound a ha
      omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · omega
      rcases List.mem_cons.mp ha with rfl|ha
      · omega
      have := bound a ha
      omega

theorem delayed_attained (k : Nat) :
    ∃ n : Nat, ∃ xs : List Nat, xs.length = k ∧ xs.Pairwise (· < ·) ∧
      (∀ a ∈ xs, Hit n 5 a) ∧ n%3 ≠ phase 5 5 ∧ mass xs = delayed 5 5 k := by
  obtain ⟨len,inc,bound⟩ := delayed_five 0 k
  refine ⟨30*(k+1), tracks 5 5 25 k, len, inc, ?_, by unfold phase; omega, rfl⟩
  intro a ha
  have h := bound a ha
  refine ⟨by omega, by omega, by decide, by omega, ?_⟩
  intro d hd dvd
  by_cases e : 5 ≤ d
  · exact e
  have cases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases cases with rfl|rfl|rfl <;> omega

example : tracks 7 11 39 4 = [11,39,53,81] := by decide
example : phase 5 5 ≠ phase 7 11 := by decide
example : phase 5 5 = phase 11 11 := by decide

#print axioms short_phase
#print axioms delayed_gap
#print axioms track_bound
#print axioms delayed_bound
#print axioms incompatible
#print axioms joint_cap
#print axioms delayed_attained
end Erdos460.HarmonicReuse
