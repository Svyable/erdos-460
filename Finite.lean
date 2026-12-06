module
public import Mathlib

@[expose] public section

/-! Erdős 460: proper-only truncated reciprocal sums.
The finite translated greedy rule covers both conventions described in
the problem discussion. This is not a solution of the full truncated question. -/


open scoped BigOperators
open Filter
namespace Erdos460

/-- A number has no prime factor at most the cutoff (1 is always rough). -/
def Rough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

/-- Translated integers m=n-a corresponding to the forced rough offsets. -/
noncomputable def roughSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter fun m ↦ Rough m (n - m)

/-- Pairwise coprime translated integers in [1,n). -/
def Admissible (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Ico 1 n ∧ (A : Set ℕ).Pairwise Nat.Coprime

/-- Exact finite greedy rule in translated coordinates. Larger m means
an earlier offset. With includeZero=true the initial translated integer
n is also required to be coprime to each selected m. -/
def Greedy (includeZero : Bool) (n : ℕ) (A : Finset ℕ) : Prop :=
  Admissible n A ∧
  (∀ m ∈ A, includeZero = true → Nat.Coprime m n) ∧
  ∀ m ∈ Finset.Ico 1 n, (includeZero = true → Nat.Coprime m n) →
    (∀ b ∈ A, m < b → Nat.Coprime m b) → m ∈ A

/-- Shifted reciprocal weight of the translated set. -/
noncomputable def weight (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ m ∈ A, 1 / ((n - m : ℕ) : ℝ)

/-- The proper-only sum: the selected offsets with a prime divisor of
their translate no larger than the offset. -/
noncomputable def properWeight (n : ℕ) (A : Finset ℕ) : ℝ :=
  weight n (A \ roughSet n)


private theorem exists_greedyOn (k : ℕ) :
    ∀ U : Finset ℕ, (∀ x ∈ U, x < k) →
      ∃ A : Finset ℕ, A ⊆ U ∧ (A : Set ℕ).Pairwise Nat.Coprime ∧
        ∀ x ∈ U, (∀ y ∈ A, x < y → Nat.Coprime x y) → x ∈ A := by
  classical
  induction k with
  | zero =>
    intro U hU
    refine ⟨∅, by simp, ?_, ?_⟩
    · simp
    · intro x hx _
      exact (Nat.not_lt_zero x (hU x hx)).elim
  | succ k ih =>
    intro U hU
    by_cases hk : k ∈ U
    · let V := U.filter (fun x ↦ x < k ∧ Nat.Coprime x k)
      have hv : ∀ x ∈ V, x < k := by
        intro x hx
        exact (Finset.mem_filter.mp hx).2.1
      obtain ⟨A, hAs, hAp, hAg⟩ := ih V hv
      have hAU : A ⊆ U := fun x hx ↦ (Finset.mem_filter.mp (hAs hx)).1
      have hAc : ∀ x ∈ A, Nat.Coprime x k := fun x hx ↦
        (Finset.mem_filter.mp (hAs hx)).2.2
      refine ⟨insert k A, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hk
        · exact hAU hx
      · intro x hx y hy hxy
        change x ∈ insert k A at hx
        change y ∈ insert k A at hy
        rcases Finset.mem_insert.mp hx with hxe | hxA
        · rcases Finset.mem_insert.mp hy with hye | hyA
          · exact (hxy (hxe.trans hye.symm)).elim
          · rw [hxe]
            exact (hAc y hyA).symm
        · rcases Finset.mem_insert.mp hy with hye | hyA
          · rw [hye]
            exact hAc x hxA
          · exact hAp hxA hyA hxy
      · intro x hx hcop
        by_cases heq : x = k
        · simp [heq]
        have hxk : x < k := by have := hU x hx; omega
        have hxc : Nat.Coprime x k :=
          hcop k (Finset.mem_insert_self _ _) hxk
        have hxV : x ∈ V := Finset.mem_filter.mpr ⟨hx, hxk, hxc⟩
        exact Finset.mem_insert_of_mem
          (hAg x hxV (fun y hy hxy ↦ hcop y (Finset.mem_insert_of_mem hy) hxy))
    · apply ih U
      intro x hx
      have h := hU x hx
      have hne : x ≠ k := fun he ↦ hk (he ▸ hx)
      omega

/-- A finite greedy set exists for every input and both initial conventions. -/
theorem greedy_exists (b : Bool) (n : ℕ) : ∃ A : Finset ℕ, Greedy b n A := by
  classical
  let U := (Finset.Ico 1 n).filter (fun m ↦ b = true → Nat.Coprime m n)
  have hU : ∀ x ∈ U, x < n := by
    intro x hx
    exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
  obtain ⟨A, hAs, hAp, hAg⟩ := exists_greedyOn n U hU
  refine ⟨A, ⟨?_, hAp⟩, ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp (hAs hx)).1
  · intro x hx
    exact (Finset.mem_filter.mp (hAs hx)).2
  · intro x hx hzero hcop
    exact hAg x (Finset.mem_filter.mpr ⟨hx, hzero⟩) hcop


private theorem rough_coprime_later {n m b : ℕ} (hm : Rough m (n-m))
    (hmb : m < b) (hbn : b ≤ n) : Nat.Coprime m b := by
  by_contra hc
  obtain ⟨p, hp, hpm, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hgap : p ∣ b - m := Nat.dvd_sub hpb hpm
  have hle : p ≤ b - m := Nat.le_of_dvd (Nat.sub_pos_of_lt hmb) hgap
  have hle' : p ≤ n - m := by omega
  rcases hm with hOne | hDiv
  · subst m
    exact hp.not_dvd_one hpm
  · exact (not_lt_of_ge hle') (hDiv p hp hpm)

theorem rough_forced {b : Bool} {n : ℕ} {A : Finset ℕ}
    (h : Greedy b n A) : roughSet n ⊆ A := by
  classical
  intro m hm
  have hm' : m ∈ Finset.Ico 1 n ∧ Rough m (n - m) := by
    simpa only [roughSet, Finset.mem_filter] using hm
  have hmn : m < n := (Finset.mem_Ico.mp hm'.1).2
  apply h.2.2 m hm'.1
  · intro _
    exact rough_coprime_later hm'.2 hmn le_rfl
  · intro a ha hma
    exact rough_coprime_later hm'.2 hma
      (Finset.mem_Ico.mp (h.1.1 ha)).2.le



/-- In the zero-included convention, any prime dividing n is absent
from every selected positive translate. -/
theorem selected_avoids_prime_of_dvd_n {n m p : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hm : m ∈ A) (hp : p.Prime) (hn : p ∣ n) :
    ¬ p ∣ m := by
  intro hpm
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpm, hn⟩)
    (hG.2.1 m hm rfl)

/-- In the no-zero convention, the residue -1 modulo the small primes
reserves each small prime for a forced rough translate. -/
theorem proper_avoids_prime_of_dvd_succ {n y m p : ℕ} {A : Finset ℕ}
    (hG : Greedy false n A) (hn : y < n)
    (hdiv : ∀ q : ℕ, q.Prime → q ≤ y → q ∣ n+1)
    (hm : m ∈ A \ roughSet n) (hp : p.Prime) (hpy : p ≤ y) :
    ¬ p ∣ m := by
  classical
  let t := n+1-p
  have hp2 := hp.two_le
  have ht : t ∈ Finset.Ico 1 n := by
    apply Finset.mem_Ico.mpr
    dsimp [t]
    omega
  have htd : n-t = p-1 := by
    dsimp [t]
    omega
  have hpt : p ∣ t := Nat.dvd_sub (hdiv p hp hpy) (dvd_refl p)
  have htr : Rough t (n-t) := by
    right
    intro q hq hqt
    rw [htd]
    by_contra hbad
    have hqy : q ≤ y := by omega
    have hqp := Nat.dvd_sub (hdiv q hq hqy) hqt
    have heq : n+1-t=p := by
      dsimp [t]
      omega
    rw [heq] at hqp
    have hqeq := (hp.dvd_iff_eq hq.ne_one).mp hqp
    omega
  have htR : t ∈ roughSet n := Finset.mem_filter.mpr ⟨ht,htr⟩
  have htA := rough_forced hG htR
  have hmA := (Finset.mem_sdiff.mp hm).1
  have hmt : m ≠ t := by
    intro he
    exact (Finset.mem_sdiff.mp hm).2 (by simpa [he] using htR)
  intro hpm
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpm,hpt⟩)
    (hG.1.2 hmA htA hmt)

end Erdos460
