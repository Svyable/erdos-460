module
public import Finite
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Log-normalized all-divisor carriers for Erdős 460(iii)

Candidate source; independent integer controls only, kernel replay pending.
No pointwise lower bound or resolution is claimed.
-/

open scoped BigOperators ArithmeticFunction

set_option autoImplicit false

namespace Erdos460.LogCarrier

noncomputable def carriers (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun d ↦
    2 ≤ d ∧ 0 < n % d ∧ n - n % d ∈ roughSet n

def own (n d : ℕ) : ℕ := n - n % d

theorem own_eq_mul (n d : ℕ) : own n d = d * (n / d) := by
  unfold own
  have h := Nat.mod_add_div n d
  omega

theorem mod_eq_offset {n m d : ℕ} (hdm : d ∣ m) (hmn : m ≤ n)
    (hgap : n - m < d) : n % d = n - m := by
  have h1 : n = (n - m) + m := (Nat.sub_add_cancel hmn).symm
  have h2 : n % d = ((n - m) + m) % d := by rw [← h1]
  rw [h2, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdm, add_zero, Nat.mod_mod,
    Nat.mod_eq_of_lt hgap]

theorem mem_carriers {n d : ℕ} :
    d ∈ carriers n ↔ d < n ∧ 2 ≤ d ∧ 0 < n % d ∧ own n d ∈ roughSet n := by
  classical
  unfold carriers own
  simp only [Finset.mem_filter, Finset.mem_range]

/-- Every nonunit divisor of a rough translate knows its offset. -/
theorem divisor_carrier {n m d : ℕ} (hm : m ∈ roughSet n)
    (hd : d ∈ m.divisors.erase 1) :
    d ∈ carriers n ∧ own n d = m := by
  classical
  have hm' := hm
  unfold roughSet at hm'
  have hmi : m ∈ Finset.Ico 1 n := (Finset.mem_filter.mp hm').1
  obtain ⟨hm1, hmn⟩ := Finset.mem_Ico.mp hmi
  have hm0 : 0 < m := by omega
  obtain ⟨hdne, hddiv⟩ := Finset.mem_erase.mp hd
  have hdm : d ∣ m := (Nat.mem_divisors.mp hddiv).1
  have hd0 : 0 < d := by
    by_contra hh
    have he : d = 0 := by omega
    rw [he] at hdm
    simp at hdm
    omega
  have hd2 : 2 ≤ d := by omega
  have hdle : d ≤ m := Nat.le_of_dvd hm0 hdm
  have hpp : d.minFac.Prime := Nat.minFac_prime hdne
  have hpm : d.minFac ∣ m := dvd_trans (Nat.minFac_dvd d) hdm
  have hr : Rough m (n-m) := (Finset.mem_filter.mp hm').2
  have hgap : n-m < d.minFac := by
    rcases hr with he | hp
    · omega
    · exact hp _ hpp hpm
  have hlt : n-m < d := lt_of_lt_of_le hgap (Nat.minFac_le hd0)
  have hmod := mod_eq_offset hdm (by omega) hlt
  have heq : own n d = m := by unfold own; omega
  refine ⟨mem_carriers.mpr ⟨by omega, hd2, by omega, ?_⟩, heq⟩
  rw [heq]
  exact hm

/-- Conversely, the residue carrier is a nonunit divisor of its unique translate. -/
theorem carrier_divisor {n d : ℕ} (hd : d ∈ carriers n) :
    own n d ∈ roughSet n ∧ d ∈ (own n d).divisors.erase 1 := by
  classical
  obtain ⟨hdn, hd2, hr, hm⟩ := mem_carriers.mp hd
  have hm' := hm
  unfold roughSet at hm'
  have hmi : own n d ∈ Finset.Ico 1 n := (Finset.mem_filter.mp hm').1
  have hm0 : own n d ≠ 0 := by
    have h := (Finset.mem_Ico.mp hmi).1
    omega
  refine ⟨hm, Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨?_, hm0⟩⟩⟩
  rw [own_eq_mul]
  exact dvd_mul_right _ _

/-- Proper complementary divisors form an involution preserving the offset. -/
theorem cofactor_mirror {n d : ℕ} (hd : d ∈ carriers n)
    (hq : 1 < n / d) :
    n / d ∈ carriers n ∧ n % (n / d) = n % d ∧ n / (n / d) = d := by
  classical
  obtain ⟨hm, _⟩ := carrier_divisor hd
  have hm' := hm
  unfold roughSet at hm'
  have hmi : own n d ∈ Finset.Ico 1 n := (Finset.mem_filter.mp hm').1
  have hm0 : own n d ≠ 0 := by
    have h := (Finset.mem_Ico.mp hmi).1
    omega
  have hqdiv : n / d ∣ own n d := by
    rw [own_eq_mul]
    exact dvd_mul_left _ _
  have hqmem : n / d ∈ (own n d).divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hqdiv, hm0⟩⟩
  obtain ⟨hc, he⟩ := divisor_carrier hm hqmem
  have hr : n % (n / d) = n % d := by
    have h1 := Nat.mod_le n d
    have h2 := Nat.mod_le n (n / d)
    unfold own at he
    omega
  have hmul : (n / d) * (n / (n / d)) = (n / d) * d := by
    calc
      _ = own n (n / d) := (own_eq_mul _ _).symm
      _ = own n d := he
      _ = d * (n / d) := own_eq_mul _ _
      _ = _ := Nat.mul_comm _ _
  exact ⟨hc, hr, Nat.mul_left_cancel (by omega) hmul⟩

/-- The log-weighted carrier sum counts the logarithm of every rough translate
exactly once. Prime powers contribute their base logarithm, not their power
logarithm. All other divisors have zero Mangoldt weight. -/
theorem carrier_sum_eq_log_weight (n : ℕ) :
    (∑ d ∈ carriers n, Λ d / ((n % d : ℕ) : ℝ)) =
      ∑ m ∈ roughSet n, Real.log (m : ℝ) / ((n-m : ℕ) : ℝ) := by
  classical
  calc
    _ = ∑ x ∈ (roughSet n).sigma (fun m ↦ m.divisors.erase 1),
        Λ x.2 / ((n-x.1 : ℕ) : ℝ) := by
      refine Finset.sum_nbij' (fun d ↦ (⟨own n d, d⟩ : Σ _ : ℕ, ℕ))
        (fun x ↦ x.2) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        exact Finset.mem_sigma.mpr (carrier_divisor hd)
      · intro x hx
        obtain ⟨m,d⟩ := x
        obtain ⟨hm,hd⟩ := Finset.mem_sigma.mp hx
        exact (divisor_carrier hm hd).1
      · intro d _
        rfl
      · intro x hx
        obtain ⟨m,d⟩ := x
        obtain ⟨hm,hd⟩ := Finset.mem_sigma.mp hx
        change (⟨own n d, d⟩ : Σ _ : ℕ, ℕ) = ⟨m,d⟩
        rw [(divisor_carrier hm hd).2]
      · intro d _
        have hsub : n - own n d = n % d := by
          unfold own
          have := Nat.mod_le n d
          omega
        change Λ d / ((n % d : ℕ) : ℝ) = Λ d / ((n - own n d : ℕ) : ℝ)
        rw [hsub]
    _ = ∑ m ∈ roughSet n, ∑ d ∈ m.divisors.erase 1,
        Λ d / ((n-m : ℕ) : ℝ) := Finset.sum_sigma _ _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_erase _ ArithmeticFunction.vonMangoldt_apply_one,
        ArithmeticFunction.vonMangoldt_sum]

end Erdos460.LogCarrier

#print axioms Erdos460.LogCarrier.divisor_carrier
#print axioms Erdos460.LogCarrier.carrier_divisor
#print axioms Erdos460.LogCarrier.cofactor_mirror
#print axioms Erdos460.LogCarrier.carrier_sum_eq_log_weight
