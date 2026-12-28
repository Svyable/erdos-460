module
public import GreedyUniformShell

@[expose] public section

/-!
# Growing-scale sharpness of the forced-rough harmonic shift tariff

Wilson's theorem constructs a singleton rough offset in a growing
window. The resulting defect/selected-mass ratio tends to three.
This does not bound the rough mass outside the chosen window.
-/

open scoped BigOperators
open Finset
namespace Erdos460.RoughWilsonShell
open GreedyShiftBudget

def square (L : ℕ) : ℕ := (2*L).factorial ^ 2
def endpoint (L : ℕ) : ℕ := 2*L+1+square L

theorem square_ge (L : ℕ) : 2*L ≤ square L := by
  unfold square
  rw [pow_two]
  exact (Nat.self_le_factorial _).trans
    (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

theorem square_dvd {L p : ℕ} (hp : p.Prime) (hle : p ≤ 2*L) :
    p ∣ square L := by
  unfold square
  rw [pow_two]
  exact dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hle) _

theorem wilson_square {L : ℕ} (hp : (2*L+1).Prime) :
    2*L+1 ∣ square L-1 := by
  let _ : Fact (2*L+1).Prime := ⟨hp⟩
  have hpos : 1 ≤ square L := Nat.succ_le_of_lt (pow_pos (Nat.factorial_pos _) _)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_one]
  unfold square
  rw [Nat.cast_pow]
  have hw := ZMod.wilsons_lemma (2*L+1)
  rw [show 2*L+1-1=2*L by omega] at hw
  rw [hw]
  ring

theorem other_blocker {L a : ℕ} (hL : 3≤L) (hp : (2*L+1).Prime)
    (ha : L+1≤a) (ha' : a≤3*L) (hne : a≠2*L) :
    ∃ p : ℕ, p.Prime ∧ p≤a ∧ p ∣ endpoint L-a := by
  have hM := square_ge L
  by_cases hleft : a<2*L
  · let d := 2*L+1-a
    have hd : 2≤d := by dsimp [d]; omega
    obtain ⟨p,hp',hpd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
    have hpd' : p≤d := Nat.le_of_dvd (by omega) hpd
    have hda : d≤a := by dsimp [d]; omega
    have hdL : d≤2*L := by dsimp [d]; omega
    refine ⟨p,hp',hpd'.trans hda,?_⟩
    have he : endpoint L-a = square L+d := by unfold endpoint; dsimp [d]; omega
    rw [he]
    exact dvd_add (square_dvd hp' (hpd'.trans hdL)) hpd
  · by_cases heq : a=2*L+1
    · refine ⟨2,Nat.prime_two,by omega,?_⟩
      have he : endpoint L-a=square L := by unfold endpoint; omega
      rw [he]
      exact square_dvd Nat.prime_two (by omega)
    · by_cases heq' : a=2*L+2
      · refine ⟨2*L+1,hp,by omega,?_⟩
        have he : endpoint L-a=square L-1 := by unfold endpoint; omega
        rw [he]
        exact wilson_square hp
      · let d := a-(2*L+1)
        have hd : 2≤d := by dsimp [d]; omega
        obtain ⟨p,hp',hpd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
        have hpd' : p≤d := Nat.le_of_dvd (by omega) hpd
        have hda : d≤a := by dsimp [d]; omega
        have hdL : d≤2*L := by dsimp [d]; omega
        refine ⟨p,hp',hpd'.trans hda,?_⟩
        have he : endpoint L-a = square L-d := by unfold endpoint; dsimp [d]; omega
        rw [he]
        exact Nat.dvd_sub (square_dvd hp' (hpd'.trans hdL)) hpd

/-- Exactly one rough offset survives the entire growing window. -/
theorem rough_singleton {L a : ℕ} (hL : 3≤L) (hp : (2*L+1).Prime)
    (ha : L+1≤a) (ha' : a≤3*L) :
    Rough (endpoint L-a) a ↔ a=2*L := by
  have hM := square_ge L
  constructor
  · intro hr
    by_contra hne
    obtain ⟨p,hp',hpa,hpd⟩ := other_blocker hL hp ha ha' hne
    rcases hr with h | h
    · unfold endpoint at h
      omega
    · exact (not_lt_of_ge hpa) (h p hp' hpd)
  · intro he
    subst a
    right
    intro p hp' hpd
    by_contra! hle
    have hdiv := square_dvd hp' hle
    have hone := Nat.dvd_sub hpd hdiv
    have he : endpoint L-2*L-square L=1 := by unfold endpoint; omega
    rw [he] at hone
    exact hp'.not_dvd_one hone

theorem member_singleton {L a : ℕ} (hL : 3≤L) (hp : (2*L+1).Prime)
    (ha : L+1≤a) (ha' : a≤3*L) :
    endpoint L-a ∈ roughSet (endpoint L) ↔ a=2*L := by
  classical
  have hM := square_ge L
  have hI : endpoint L-a ∈ Ico 1 (endpoint L) := by
    apply mem_Ico.mpr
    unfold endpoint
    omega
  have hs : endpoint L-(endpoint L-a) = a := by unfold endpoint; omega
  simp only [roughSet,mem_filter,hI,true_and,hs]
  exact rough_singleton hL hp ha ha'

theorem growing_shell_mass {L : ℕ} (hL : 3≤L) (hp : (2*L+1).Prime) :
    selectedWeight (endpoint L) (roughSet (endpoint L)) (Icc (L+1) (3*L-1)) =
      (1:ℝ)/(2*L : ℕ) := by
  classical
  have hcen : endpoint L-2*L ∈ roughSet (endpoint L) :=
    (member_singleton hL hp (by omega) (by omega)).2 rfl
  unfold selectedWeight
  rw [Finset.sum_eq_single (2*L)]
  · simp [hcen]
  · intro a ha hne
    have hb := mem_Icc.mp ha
    have hn : endpoint L-a ∉ roughSet (endpoint L) :=
      fun hm => hne ((member_singleton hL hp hb.1 (by omega)).1 hm)
    simp [hn]
  · intro hn
    exact (hn (mem_Icc.mpr (by omega))).elim

theorem growing_defects {L : ℕ} (hL : 3≤L) (hp : (2*L+1).Prime) :
    ({L+1,2*L} : Finset ℕ) ⊆ Icc (L+1) (2*L) ∧
    ∀ a ∈ ({L+1,2*L} : Finset ℕ),
      (endpoint L-a ∈ roughSet (endpoint L) ∧
        endpoint L-(a+(L-1)) ∉ roughSet (endpoint L)) ∨
      (endpoint L-(a+(L-1)) ∈ roughSet (endpoint L) ∧
        endpoint L-a ∉ roughSet (endpoint L)) := by
  constructor
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> exact mem_Icc.mpr (by omega)
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · right
      constructor
      · apply (member_singleton hL hp (by omega) (by omega)).2
        omega
      · intro hm
        have he := (member_singleton hL hp (by omega) (by omega)).1 hm
        omega
    · left
      constructor
      · exact (member_singleton hL hp (by omega) (by omega)).2 rfl
      · intro hm
        have he := (member_singleton hL hp (by omega) (by omega)).1 hm
        omega

/-- Exact ratio of the two discrepancy weights to the unique rough weight. -/
theorem growing_ratio {L : ℕ} (hL : 3≤L) (hp : (2*L+1).Prime) :
    (∑ a∈({L+1,2*L} : Finset ℕ), (1:ℝ)/a) /
        selectedWeight (endpoint L) (roughSet (endpoint L)) (Icc (L+1) (3*L-1)) =
      1 + (2*(L:ℝ))/((L:ℝ)+1) := by
  have hne : L+1 ∉ ({2*L}:Finset ℕ) := by
    simp only [mem_singleton]
    omega
  rw [sum_insert hne, sum_singleton, growing_shell_mass hL hp]
  push_cast
  have hpos : (0:ℝ)<(L:ℝ) := by exact_mod_cast (by omega : 0<L)
  field_simp [ne_of_gt hpos, ne_of_gt (show (0:ℝ)<(L:ℝ)+1 by linarith)]
  ring

/-- There are arbitrary large scales, not only a fixed CRT prefix. -/
theorem arbitrarily_large_window (K : ℕ) :
    ∃ L : ℕ, K≤L ∧ 3≤L ∧ (2*L+1).Prime ∧
      ∀ a : ℕ, L+1≤a → a≤3*L →
        (Rough (endpoint L-a) a ↔ a=2*L) := by
  obtain ⟨p,hpK,hp⟩ := Nat.exists_infinite_primes (2*K+7)
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  let L := p/2
  have hL : 2*L+1=p := by dsimp [L]; omega
  have hprime : (2*L+1).Prime := by rw [hL]; exact hp
  have hLK : K≤L := by dsimp [L]; omega
  have hL3 : 3≤L := by dsimp [L]; omega
  exact ⟨L,hLK,hL3,hprime,fun a ha ha' => rough_singleton (a := a) hL3 hprime ha ha'⟩

end Erdos460.RoughWilsonShell

#print axioms Erdos460.RoughWilsonShell.square_ge
#print axioms Erdos460.RoughWilsonShell.square_dvd
#print axioms Erdos460.RoughWilsonShell.wilson_square
#print axioms Erdos460.RoughWilsonShell.other_blocker
#print axioms Erdos460.RoughWilsonShell.rough_singleton
#print axioms Erdos460.RoughWilsonShell.member_singleton
#print axioms Erdos460.RoughWilsonShell.growing_shell_mass
#print axioms Erdos460.RoughWilsonShell.growing_defects
#print axioms Erdos460.RoughWilsonShell.arbitrarily_large_window
#print axioms Erdos460.RoughWilsonShell.growing_ratio
