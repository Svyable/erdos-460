import Harmonic

namespace Erdos460.Ternary
open Erdos460.HarmonicReuse

/-- Primality stated as minimality among nontrivial divisors, as in Hit. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, 1 < d → d ∣ p → p ≤ d

/-- No nontrivial divisor at most the offset. -/
def Clear (n a : Nat) : Prop := ∀ d, 1 < d → d ∣ n-a → a < d

def Wheel (D n : Nat) : Prop :=
  D < n ∧ n%3 ≠ 0 ∧ ∀ d, d ≤ D → d%3 ≠ 0 → d ∣ n

private theorem coprime_three {d : Nat} (hd : d%3 ≠ 0) : Nat.Coprime d 3 := by
  have h := Nat.gcd_dvd_right d 3
  have h1 := Nat.gcd_dvd_left d 3
  have pos := Nat.pos_of_dvd_of_pos h (by decide)
  have le := Nat.le_of_dvd (by decide) h
  change Nat.gcd d 3 = 1
  generalize Nat.gcd d 3 = g at *
  have cases : g = 1 ∨ g = 2 ∨ g = 3 := by omega
  rcases cases with rfl|rfl|rfl <;> omega

private theorem strip {d j p : Nat} (hd : d%3 ≠ 0) (h : d ∣ 3^j*p) : d ∣ p :=
  ((coprime_three hd).pow_right j).dvd_of_dvd_mul_left h

/-- Construct a multiple of every integer through D missing the factor 3.
Squares normalize the common residue to one. -/
private theorem build (D : Nat) :
    ∃ m : Nat, m%3 = 1 ∧ ∀ d, d ≤ D → d%3 ≠ 0 → d ∣ m := by
  induction D with
  | zero =>
    refine ⟨1, rfl, ?_⟩
    intro d h hd
    omega
  | succ D ih =>
    obtain ⟨m,hm,all⟩ := ih
    by_cases h : (D+1)%3 = 0
    · exact ⟨m,hm,fun d le hd => all d (by omega) hd⟩
    refine ⟨m*((D+1)*(D+1)), ?_, ?_⟩
    · rw [Nat.mul_mod, hm, Nat.mul_mod (D+1) (D+1) 3]
      have e : (D+1)%3 = 1 ∨ (D+1)%3 = 2 := by omega
      rcases e with e|e <;> rw [e] <;> decide
    · intro d le hd
      by_cases e : d = D+1
      · subst d
        exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
      exact Nat.dvd_mul_right_of_dvd (all d (by omega) hd) _

theorem late_wheel (D K r : Nat) (hr : r = 1 ∨ r = 2) :
    ∃ n, K < n ∧ n%3 = r ∧ Wheel D n := by
  obtain ⟨m,hm,all⟩ := build D
  have pos : 0 < m := by omega
  let t := 3*(K+D+1)+r
  have big : t ≤ m*t := by
    simpa using Nat.mul_le_mul_right t (show 1 ≤ m by omega)
  have e : (m*t)%3 = r := by
    rw [Nat.mul_mod, hm, Nat.one_mul]
    unfold t
    omega
  have kt : K < t := by unfold t; omega
  have dt : D < t := by unfold t; omega
  exact ⟨m*t, Nat.lt_of_lt_of_le kt big, e, Nat.lt_of_lt_of_le dt big, by omega,
    fun d le hd => Nat.dvd_mul_right_of_dvd (all d le hd) t⟩

private theorem factor (a : Nat) (ha : 0 < a) :
    ∃ j d : Nat, a = 3^j*d ∧ d%3 ≠ 0 := by
  by_cases h : a%3 = 0
  · obtain ⟨b,e⟩ := Nat.dvd_of_mod_eq_zero h
    have lt : b < a := by omega
    obtain ⟨j,d,f,hd⟩ := factor b (by omega)
    refine ⟨j+1,d,?_,hd⟩
    rw [e,f,Nat.pow_succ]
    ac_rfl
  exact ⟨0,a,by simp,h⟩
termination_by a

/-- Exact prefix classification, including the offset one. -/
theorem clear_iff {D n a : Nat} (w : Wheel D n) (ha : 0 < a) (le : a ≤ D) :
    Clear n a ↔ ∃ j : Nat, a = 3^j := by
  obtain ⟨dn,n3,all⟩ := w
  constructor
  · intro clear
    obtain ⟨j,d,e,hd⟩ := factor a ha
    have div : d ∣ a := ⟨3^j,by exact e.trans (Nat.mul_comm _ _)⟩
    have da := Nat.le_of_dvd ha div
    have one : d = 1 := by
      by_cases c : 1 < d
      · have := clear d c (Nat.dvd_sub (all d (by omega) hd) div)
        omega
      omega
    exact ⟨j, by rw [e,one,Nat.mul_one]⟩
  · rintro ⟨j,rfl⟩ d hd div
    by_cases h : 3^j < d
    · exact h
    have nz : d%3 ≠ 0 := by
      intro dz
      have v := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero dz) div
      cases j with
      | zero => simp only [Nat.pow_zero] at h; omega
      | succ j =>
        have t : 3 ∣ 3^(j+1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
        omega
    have e := (Nat.dvd_sub_iff_right (by omega : 3^j ≤ n) (all d (by omega) nz)).mp div
    have u : d ∣ 1 := strip (j := j) nz (by simpa using e)
    have := Nat.le_of_dvd (by decide) u
    omega

theorem chain_hit {D n p j : Nat} (w : Wheel D n) (pr : Prime p)
    (hp : 5 ≤ p) (le : 3^j*p ≤ D) (away : (3^j*p)%3 ≠ n%3) :
    Hit n p (3^j*p) := by
  obtain ⟨dn,n3,all⟩ := w
  have div : p ∣ 3^j*p := Nat.dvd_mul_left _ _
  have pos : 0 < 3^j := Nat.pow_pos_iff.mpr (.inl (by decide))
  have h := Nat.le_of_dvd (Nat.mul_pos pos (by omega : 0 < p)) div
  have pn : p%3 ≠ 0 := by
    intro z
    have := pr.2 3 (by decide) (Nat.dvd_of_mod_eq_zero z)
    omega
  refine ⟨by omega,h,pr.1,Nat.dvd_sub (all p (by omega) pn) div,?_⟩
  intro d hd dvd
  by_cases e : p ≤ d
  · exact e
  have nz : d%3 ≠ 0 := by
    intro z
    have := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero z) dvd
    omega
  have t := (Nat.dvd_sub_iff_right (by omega : 3^j*p ≤ n) (all d (by omega) nz)).mp dvd
  exact pr.2 d hd (strip nz t)

/-- A whole residue class of primes, to every depth fitting the same
prefix. At that very endpoint, the only clear offsets are powers of 3. -/
theorem simultaneous (D K r : Nat) (hr : r = 1 ∨ r = 2) :
    ∃ n, K < n ∧ D < n ∧ n%3 = 3-r ∧
      (∀ a, 0 < a → a ≤ D → (Clear n a ↔ ∃ j : Nat, a = 3^j)) ∧
      ∀ p j : Nat, Prime p → 5 ≤ p → p%3 = r → 3^j*p ≤ D → Hit n p (3^j*p) := by
  obtain ⟨n,late,res,w⟩ := late_wheel D K (3-r) (by omega)
  refine ⟨n,late,w.1,res,fun _ ha h => clear_iff w ha h,?_⟩
  intro p j pr hp e le
  apply chain_hit w pr hp le
  cases j with
  | zero => simp only [Nat.pow_zero,Nat.one_mul]; omega
  | succ j =>
    have t : 3 ∣ 3^(j+1)*p := by
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
    omega

theorem necessary {n p : Nat} (hp : 5 ≤ p) (a : Hit n p p) (b : Hit n p (3*p)) :
    p%3 = 3 - n%3 := by
  have np : p%3 ≠ 0 := by
    intro h
    have := a.2.2.2.2 3 (by decide)
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) a.2.2.2.1)
    omega
  have h1 := a.1
  have h2 := b.1
  have n3 : n%3 ≠ 0 := by
    intro h
    have := b.2.2.2.2 3 (by decide) (by omega)
    omega
  have ne : n%3 ≠ p%3 := by
    intro h
    have := a.2.2.2.2 3 (by decide) (by omega)
    omega
  omega

/-- Exact criterion for simultaneous saturation of the first two slots. -/
theorem pair_iff (P : Nat → Prop) (B : Nat)
    (valid : ∀ p, P p → Prime p ∧ 5 ≤ p ∧ p ≤ B) :
    (∃ n, ∀ p, P p → Hit n p p ∧ Hit n p (3*p)) ↔
    (∃ r, (r = 1 ∨ r = 2) ∧ ∀ p, P p → p%3 = r) := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨if n%3 = 1 then 2 else 1, by split <;> omega, ?_⟩
    intro p hp
    have := necessary (valid p hp).2.1 (h p hp).1 (h p hp).2
    split <;> omega
  · rintro ⟨r,hr,all⟩
    obtain ⟨n,_,_,_,_,h⟩ := simultaneous (3*B) 0 r hr
    refine ⟨n,?_⟩
    intro p hp
    obtain ⟨pr,lb,ub⟩ := valid p hp
    exact ⟨by simpa using h p 0 pr lb (all p hp) (by simp only [Nat.pow_zero,Nat.one_mul]; omega),
      by simpa using h p 1 pr lb (all p hp) (by rw [Nat.pow_one]; exact Nat.mul_le_mul_left 3 ub)⟩

private theorem two_factor (m : Nat) (r : m%3 = 2) :
    ∃ p, Prime p ∧ p%3 = 2 ∧ p ∣ m := by
  by_cases pr : Prime m
  · exact ⟨m,pr,r,Nat.dvd_refl _⟩
  have ex : ∃ d, 1 < d ∧ d ∣ m ∧ d < m := by
    apply Classical.byContradiction
    intro no
    apply pr
    refine ⟨by omega,?_⟩
    intro d hd h
    exact Nat.le_of_not_lt fun lt => no ⟨d,hd,h,lt⟩
  obtain ⟨d,hd,div,lt⟩ := ex
  obtain ⟨q,eq⟩ := div
  have qp : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_zero] at eq
    omega
  have ql : q < m := by
    have := Nat.mul_le_mul_right q (show 2 ≤ d by omega)
    omega
  have cases : d%3 = 2 ∨ q%3 = 2 := by
    rw [eq,Nat.mul_mod] at r
    have a : d%3 = 0 ∨ d%3 = 1 ∨ d%3 = 2 := by omega
    rcases a with e|e|e
    · rw [e] at r; simp at r
    · rw [e] at r
      exact Or.inr (by simpa using r)
    · exact Or.inl e
  rcases cases with e|e
  · obtain ⟨p,hp,u,v⟩ := two_factor d e
    exact ⟨p,hp,u, Nat.dvd_trans v ⟨q,eq⟩⟩
  · obtain ⟨p,hp,u,v⟩ := two_factor q e
    exact ⟨p,hp,u, Nat.dvd_trans v ⟨d,eq.trans (Nat.mul_comm _ _)⟩⟩
termination_by m

theorem fresh (B : Nat) : ∃ p, Prime p ∧ p%3 = 2 ∧ B < p := by
  obtain ⟨m,hm,h⟩ := build B
  obtain ⟨p,pr,r,d⟩ := two_factor (3*m-1) (by omega)
  by_cases small : p ≤ B
  · have pm := h p small (by omega)
    have t := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd pm 3) d
    rw [show 3*m-(3*m-1) = 1 by omega] at t
    have := Nat.le_of_dvd (by decide) t
    have := pr.1
    omega
  exact ⟨p,pr,r,by omega⟩

private theorem many (k B : Nat) :
    ∃ ps : List Nat, ps.length = k ∧ ps.Pairwise (· < ·) ∧
      ∀ p ∈ ps, Prime p ∧ p%3 = 2 ∧ B < p := by
  induction k generalizing B with
  | zero => exact ⟨[],rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨p,pr,r,gt⟩ := fresh B
    obtain ⟨ps,len,inc,all⟩ := ih p
    refine ⟨p :: ps,by simp [len],
      List.pairwise_cons.mpr ⟨fun q hq => (all q hq).2.2,inc⟩,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact ⟨pr,r,gt⟩
    obtain ⟨prime,res,lt⟩ := all q h
    exact ⟨prime,res,by omega⟩

private theorem member_sum (ps : List Nat) (p : Nat) (hp : p ∈ ps) : p ≤ ps.sum := by
  induction ps with
  | nil => simp at hp
  | cons a as ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hp with e|e
    · omega
    · have := ih e; omega

/-- Arbitrarily many distinct large primes, arbitrarily deep chains
and an arbitrarily late endpoint with an exactly classified prefix. -/
theorem arbitrary_chains (k depth B K : Nat) :
    ∃ (ps : List Nat) (D n : Nat), ps.length = k ∧ ps.Pairwise (· < ·) ∧
      K < n ∧ K < D ∧ D < n ∧
      (∀ a, 0 < a → a ≤ D → (Clear n a ↔ ∃ j : Nat, a = 3^j)) ∧
      ∀ p ∈ ps, Prime p ∧ B < p ∧ 5 ≤ p ∧
        ∀ j ≤ depth, 3^j*p ≤ D ∧ Hit n p (3^j*p) := by
  obtain ⟨ps,len,inc,all⟩ := many k (B+4)
  let D := 3^depth*ps.sum + K + 1
  obtain ⟨n,late,dn,_,clear,hit⟩ := simultaneous D K 2 (.inr rfl)
  refine ⟨ps,D,n,len,inc,late,by unfold D; omega,dn,clear,?_⟩
  intro p hp
  obtain ⟨pr,r,gt⟩ := all p hp
  refine ⟨pr,by omega,by omega,?_⟩
  intro j hj
  have bound : p ≤ ps.sum := member_sum ps p hp
  have le : 3^j*p ≤ D := by
    have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hj) bound
    unfold D
    omega
  exact ⟨le,hit p j pr (by omega) r le⟩

#print axioms late_wheel
#print axioms clear_iff
#print axioms chain_hit
#print axioms simultaneous
#print axioms necessary
#print axioms pair_iff
#print axioms fresh
#print axioms arbitrary_chains
end Erdos460.Ternary
