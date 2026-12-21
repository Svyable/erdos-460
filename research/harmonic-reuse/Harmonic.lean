import Init
import Init.Data.Rat.Lemmas

namespace Erdos460.HarmonicReuse

/-- At offset a, p is the least nontrivial divisor and has activated. -/
def Hit (n p a : Nat) : Prop :=
  a < n ∧ p ≤ a ∧ 1 < p ∧ p ∣ n-a ∧
    ∀ d : Nat, 1 < d → d ∣ n-a → p ≤ d

private theorem quotient {n p a : Nat} (hp : 5 ≤ p) (h : Hit n p a) :
    ∃ u, n-a = u*p ∧ u%2 ≠ 0 ∧ u%3 ≠ 0 := by
  obtain ⟨_,_,_,hd,least⟩ := h
  obtain ⟨u,hu⟩ := hd
  rw [Nat.mul_comm] at hu
  refine ⟨u,hu,?_,?_⟩
  · intro e
    have h2 : 2 ∣ n-a := hu.symm ▸ Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero e) p
    have := least 2 (by decide) h2
    omega
  · intro e
    have h3 : 3 ∣ n-a := hu.symm ▸ Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero e) p
    have := least 3 (by decide) h3
    omega

private theorem reverse_order {n p a b u v : Nat}
    (hb : b < n) (ab : a < b) (ea : n-a = u*p) (eb : n-b = v*p) : v < u := by
  apply Nat.lt_of_not_ge
  intro e
  have := Nat.mul_le_mul_right p e
  omega

theorem pair_gap {n p a b : Nat} (hp : 5 ≤ p)
    (ha : Hit n p a) (hb : Hit n p b) (ab : a < b) : a + 2*p ≤ b := by
  obtain ⟨u,eu,hu,_⟩ := quotient hp ha
  obtain ⟨v,ev,hv,_⟩ := quotient hp hb
  have := reverse_order hb.1 ab eu ev
  have step := Nat.mul_le_mul_right p (show v+2 ≤ u by omega)
  rw [Nat.add_mul] at step
  have := hb.1
  omega

theorem triple_gap {n p a b c : Nat} (hp : 5 ≤ p)
    (ha : Hit n p a) (hb : Hit n p b) (hc : Hit n p c)
    (ab : a < b) (bc : b < c) : a + 6*p ≤ c := by
  obtain ⟨u,eu,hu,tu⟩ := quotient hp ha
  obtain ⟨v,ev,hv,tv⟩ := quotient hp hb
  obtain ⟨w,ew,hw,tw⟩ := quotient hp hc
  have h1 := reverse_order hb.1 ab eu ev
  have h2 := reverse_order hc.1 bc ev ew
  have span : w+6 ≤ u := by
    apply Nat.le_of_not_lt
    intro h
    have ev' : v = w+2 := by omega
    have eu' : u = w+4 := by omega
    rw [ev', Nat.add_mod] at tv
    rw [eu', Nat.add_mod] at tu
    have r : w%3 = 1 ∨ w%3 = 2 := by omega
    rcases r with e|e
    · rw [e] at tv
      exact tv (by decide)
    · rw [e] at tu
      exact tu (by decide)
  have step := Nat.mul_le_mul_right p span
  rw [Nat.add_mul] at step
  have := hc.1
  omega

def mass : List Nat → Rat
  | [] => 0
  | a :: xs => 1 / (a : Rat) + mass xs

private theorem mono {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    1 / (b : Rat) ≤ 1 / (a : Rat) := by
  have pa : (0 : Rat) < (a : Rat) := Rat.natCast_lt_natCast.mpr ha
  have pb : (0 : Rat) < (b : Rat) := Rat.natCast_lt_natCast.mpr (Nat.lt_of_lt_of_le ha hab)
  have hi : 0 < 1 / (a : Rat) := (Rat.lt_div_iff pa).mpr (by rw [Rat.zero_mul]; decide)
  apply Rat.le_of_mul_le_mul_right (c := (b : Rat)) _ pb
  rw [Rat.div_mul_cancel (fun e => by rw [e] at pb; exact ((Rat.lt_iff_le_and_not_ge.mp pb).2) Rat.le_refl)]
  have h := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hab) (Rat.le_of_lt hi)
  rw [Rat.div_mul_cancel (fun e => by rw [e] at pa; exact ((Rat.lt_iff_le_and_not_ge.mp pa).2) Rat.le_refl)] at h
  exact h

def slots (p L : Nat) : Nat → List Nat
  | 0 => []
  | 1 => [L]
  | k+2 => L :: (L+2*p) :: slots p (L+6*p) k

private theorem cons_le {a b : Nat} {xs ys : List Nat} (ha : 0 < a)
    (hab : a ≤ b) (h : mass xs ≤ mass ys) : mass (b :: xs) ≤ mass (a :: ys) := by
  exact Rat.le_trans (Rat.add_le_add_right.mpr (mono ha hab)) (Rat.add_le_add_left.mpr h)

/-- One bound for all hits of p at the same endpoint, across arbitrary bands. -/
theorem harmonic_cap {n p L : Nat} (hp : 5 ≤ p) (hL : 0 < L) (xs : List Nat)
    (inc : xs.Pairwise (· < ·)) (ok : ∀ a ∈ xs, L ≤ a ∧ Hit n p a) :
    mass xs ≤ mass (slots p L xs.length) := by
  match xs with
  | [] => exact Rat.le_refl
  | [a] => exact cons_le (xs := []) (ys := []) hL (ok a (by simp)).1 Rat.le_refl
  | a :: b :: ys =>
    obtain ⟨al,ha⟩ := ok a (by simp)
    have hb := (ok b (by simp)).2
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp inc
    obtain ⟨second,tail⟩ := List.pairwise_cons.mp rest
    have ab := first b (by simp)
    have gap := pair_gap hp ha hb ab
    change mass (a :: b :: ys) ≤ mass (L :: (L+2*p) :: slots p (L+6*p) ys.length)
    apply cons_le hL al
    apply cons_le (a := L+2*p) (by omega) (by omega)
    apply harmonic_cap (n := n) hp (by omega) ys tail
    intro c hc
    have hit := (ok c (by simp [hc])).2
    have := triple_gap hp ha hb hit ab (second c hc)
    exact ⟨by omega,hit⟩
termination_by xs.length
decreasing_by simp; omega

theorem across_bands {n p : Nat} (hp : 5 ≤ p) (bands : List (List Nat))
    (inc : bands.flatten.Pairwise (· < ·))
    (ok : ∀ a ∈ bands.flatten, Hit n p a) :
    mass bands.flatten ≤ mass (slots p p bands.flatten.length) :=
  harmonic_cap hp (by omega) _ inc fun a ha => ⟨(ok a ha).2.1,ok a ha⟩

private theorem five_slots (j k : Nat) :
    let xs := slots 5 (30*j+5) k
    xs.length = k ∧ xs.Pairwise (· < ·) ∧
      ∀ a ∈ xs, 30*j+5 ≤ a ∧ a < 30*(j+k)+10 ∧ (a%30 = 5 ∨ a%30 = 15) := by
  dsimp only
  match k with
  | 0 => simp [slots]
  | 1 => simp [slots]; omega
  | k+2 =>
    rw [slots, show 30*j+5+6*5 = 30*(j+1)+5 by omega]
    obtain ⟨len,inc,bound⟩ := five_slots (j+1) k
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

/-- Every length is attained by genuine least-divisor hits at p=5. -/
theorem attained (k : Nat) :
    ∃ n : Nat, ∃ xs : List Nat, xs.length = k ∧ xs.Pairwise (· < ·) ∧
      (∀ a ∈ xs, Hit n 5 a) ∧ mass xs = mass (slots 5 5 k) := by
  obtain ⟨len,inc,bound⟩ := five_slots 0 k
  refine ⟨30*k+10, slots 5 5 k, len, inc, ?_, rfl⟩
  intro a ha
  have h := bound a ha
  refine ⟨by omega, by omega, by decide, by omega, ?_⟩
  intro d hd dvd
  by_cases e : 5 ≤ d
  · exact e
  have cases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases cases with rfl|rfl|rfl <;> omega

example : mass (slots 5 5 0) = 0 := by decide
example : slots 5 5 5 = [5,15,35,45,65] := by decide
example : mass (slots 5 5 2) = 4/15 := by decide +kernel

#print axioms pair_gap
#print axioms triple_gap
#print axioms harmonic_cap
#print axioms across_bands
#print axioms attained
end Erdos460.HarmonicReuse
