import OffsetEuler
import PolynomialWindow
import Mathlib.Data.Nat.Factorization.Basic

/-! Compress the actual reciprocal sum into the cheapest surviving
representative of each multiplicative 3-power fibre. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
open scoped BigOperators
namespace Erdos460.Acquisition.PowerFiber
open OffsetEuler

def core (a : ℕ) : ℕ := a / 3^(a.factorization 3)

theorem core_factor (a : ℕ) : 3^(a.factorization 3)*core a=a :=
  Nat.ordProj_mul_ordCompl_eq_self a 3

theorem core_pos {a : ℕ} (ha : 0<a) : 0<core a :=
  Nat.ordCompl_pos 3 (by omega)

theorem core_not_three {a : ℕ} (ha : 0<a) : ¬ 3 ∣ core a :=
  Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) (by omega)

theorem same_core_ratio {m a : ℕ} (hm : 0<m) (hma : m≤a)
    (hc : core m=core a) : ∃ k, a=m*3^k := by
  have hd := core_pos hm
  have hmf := core_factor m
  have haf := core_factor a
  have he : m.factorization 3≤a.factorization 3 := by
    by_contra! h
    have hp := Nat.pow_lt_pow_right (by decide : 1<3) h
    have hh := Nat.mul_lt_mul_of_pos_right hp hd
    rw [hc] at hh hmf
    omega
  refine ⟨a.factorization 3-m.factorization 3,?_⟩
  calc
    a = 3^(a.factorization 3)*core a := haf.symm
    _ = (3^(a.factorization 3-m.factorization 3)*3^(m.factorization 3))*core m := by
      rw [Nat.pow_sub_mul_pow _ he,hc]
    _ = (3^(m.factorization 3)*core m)*3^(a.factorization 3-m.factorization 3) := by
      ac_rfl
    _ = m*3^(a.factorization 3-m.factorization 3) := by rw [hmf]

/-- A finite collection of actual powers above its actual minimum has
geometric mass at most 3/2 times the minimum's own reciprocal. -/
theorem power_mass_bound (A : Finset ℕ) (m : ℕ) (hm : 0<m)
    (h : ∀ a∈A, ∃ k, a=m*3^k) :
    mass A≤(3/2 : ℝ)*(m:ℝ)⁻¹ := by
  let Q := A.image (fun a => a/m)
  have hdiv : ∀ a∈A, m∣a := by
    intro a ha
    obtain ⟨k,hk⟩ := h a ha
    exact ⟨3^k,hk⟩
  have hinj : Set.InjOn (fun a : ℕ => a/m) (A : Set ℕ) := by
    intro a ha b hb he
    have ha' := Nat.div_mul_cancel (hdiv a ha)
    have hb' := Nat.div_mul_cancel (hdiv b hb)
    change a/m=b/m at he
    rw [he] at ha'
    exact ha'.symm.trans hb'
  have hfact : ∀ q∈Q, q∈Nat.factoredNumbers ({3}:Finset ℕ) := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨k,hk⟩ := h a ha
    rw [hk,Nat.mul_div_cancel_left _ hm]
    apply Nat.mem_factoredNumbers_iff_forall_le.mpr
    refine ⟨by positivity,?_⟩
    intro p _ hp hpd
    have hp3 := hp.dvd_of_dvd_pow hpd
    have hp' := (Nat.prime_def.mp (by decide : Nat.Prime 3)).2 p hp3
    rcases hp' with hp'|hp'
    · have := hp.one_lt
      omega
    · simp [hp']
  have hQ := factored_mass_le_product Q ({3}:Finset ℕ)
    (by intro p hp; have he : p=3 := Finset.mem_singleton.mp hp; subst p; decide) hfact
  have hQ' : mass Q≤(3/2 : ℝ) := by
    norm_num [factorProduct] at hQ ⊢
    exact hQ
  have heq : mass A=(m:ℝ)⁻¹*mass Q := by
    unfold mass
    rw [Finset.sum_image hinj,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hnat := Nat.div_mul_cancel (hdiv a ha)
    have hr : (a:ℝ)=((a/m:ℕ):ℝ)*(m:ℝ) := by exact_mod_cast hnat.symm
    rw [hr]
    simp [mul_comm]
  rw [heq,mul_comm]
  exact mul_le_mul_of_nonneg_right hQ' (by positivity)

def fiber (A : Finset ℕ) (d : ℕ) : Finset ℕ := A.filter (fun a => core a=d)

def first (A : Finset ℕ) (d : ℕ) : ℕ :=
  if h : (fiber A d).Nonempty then (fiber A d).min' h else 0

theorem fiber_nonempty {A : Finset ℕ} {d : ℕ} (hd : d∈A.image core) :
    (fiber A d).Nonempty := by
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hd
  exact ⟨a,Finset.mem_filter.mpr ⟨ha,he⟩⟩

theorem first_mem {A : Finset ℕ} {d : ℕ} (hd : d∈A.image core) :
    first A d∈fiber A d := by
  unfold first
  rw [dite_eq_left (fiber_nonempty hd)]
  exact Finset.min'_mem _ _

theorem first_le {A : Finset ℕ} {d a : ℕ} (ha : a∈fiber A d) :
    first A d≤a := by
  unfold first
  rw [dite_eq_left (show (fiber A d).Nonempty from ⟨a,ha⟩)]
  exact Finset.min'_le _ a ha

def frontier (A : Finset ℕ) : Finset ℕ := (A.image core).image (first A)

theorem frontier_subset (A : Finset ℕ) : frontier A⊆A := by
  intro a ha
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
  exact (Finset.mem_filter.mp (first_mem hd)).1

theorem first_injective (A : Finset ℕ) : Set.InjOn (first A) (A.image core : Set ℕ) := by
  intro a ha b hb he
  have ha' := (Finset.mem_filter.mp (first_mem ha)).2
  have hb' := (Finset.mem_filter.mp (first_mem hb)).2
  rw [he] at ha'
  exact ha'.symm.trans hb'

/-- Exact two-sided mass comparison for arbitrary actual finite support.
One does not replace the actual representative by its smaller core. -/
theorem frontier_mass_bounds (A : Finset ℕ) (hpos : ∀ a∈A, 0<a) :
    mass (frontier A)≤mass A ∧ mass A≤(3/2 : ℝ)*mass (frontier A) := by
  constructor
  · exact Finset.sum_le_sum_of_subset_of_nonneg (frontier_subset A) (fun _ _ _ => by positivity)
  · have hs := Finset.sum_fiberwise_of_maps_to
      (s:=A) (t:=A.image core) (g:=core)
      (fun a ha => Finset.mem_image.mpr ⟨a,ha,rfl⟩)
      (fun a : ℕ => (a:ℝ)⁻¹)
    have hsplit : (∑ d∈A.image core,mass (fiber A d))=mass A := hs
    have hlocal : ∀ d∈A.image core,
        mass (fiber A d)≤(3/2 : ℝ)*(first A d:ℝ)⁻¹ := by
      intro d hd
      have hm := first_mem hd
      have hmp := hpos _ (Finset.mem_filter.mp hm).1
      apply power_mass_bound _ _ hmp
      intro a ha
      exact same_core_ratio hmp (first_le ha)
        ((Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp ha).2.symm)
    have hh := Finset.sum_le_sum hlocal
    rw [hsplit,← Finset.mul_sum] at hh
    unfold mass frontier
    rw [Finset.sum_image (first_injective A)]
    exact hh

/-- Under the locked mask, every core of a positive selected offset has
NO prime divisor at most M. The original offset is still the cost unit. -/
theorem locked_core_rough {M a q : ℕ}
    (ha : selected (lockedEndpoint M) a) (hpos : 0<a)
    (hq : Nat.Prime q) (hqM : q≤M) : ¬ q∣core a := by
  intro hd
  have hda : q∣a := Nat.dvd_trans hd (Nat.ordCompl_dvd a 3)
  have hc := selected_offset_coprime (selected_greedy _) ha hpos
  by_cases he : q=3
  · subst q
    exact core_not_three hpos hd
  · have hqn := (locked_endpoint_spec M).2.2 q
      ⟨hq.one_lt,(Nat.prime_def.mp hq).2⟩ hqM he
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt hda hqn hc

noncomputable def residualFrontier (X : ℕ→ℕ) (M : ℕ) : ℝ :=
  mass (frontier (tail (lockedEndpoint M) (X M) (selected (lockedEndpoint M))))

theorem residual_frontier_bounds (X : ℕ→ℕ) (M : ℕ) :
    residualFrontier X M≤lockedResidual X M ∧
    lockedResidual X M≤(3/2 : ℝ)*residualFrontier X M := by
  classical
  apply frontier_mass_bounds
  intro a ha
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1

theorem cofinal_frontier_iff (X : ℕ→ℕ) :
    CofinalBound (lockedResidual X) ↔ CofinalBound (residualFrontier X) := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,fun N => ?_⟩
    obtain ⟨M,hN,hM,hc⟩ := hC N
    exact ⟨M,hN,hM,le_trans (residual_frontier_bounds X M).1 hc⟩
  · rintro ⟨C,hC⟩
    refine ⟨(3/2 : ℝ)*C,fun N => ?_⟩
    obtain ⟨M,hN,hM,hc⟩ := hC N
    exact ⟨M,hN,hM,le_trans (residual_frontier_bounds X M).2
      (mul_le_mul_of_nonneg_left hc (by norm_num))⟩

/-- Compose with the already proved polynomial retirement, not a new
endpoint sequence. Only the actual least selected offset in each rough
core fibre after M^K is needed. -/
theorem polynomial_frontier_iff {K : ℕ} (hK : 1≤K) :
    CofinalBound lockedCost ↔ CofinalBound (residualFrontier (fun M => M^K)) :=
  (polynomial_residual_iff hK).trans (cofinal_frontier_iff _)

theorem polynomial_frontier_refutes_divergence {K : ℕ} (hK : 1≤K)
    (h : CofinalBound (residualFrontier (fun M => M^K))) : ¬ GreedyDivergence :=
  locked_cofinal_refutes_divergence ((polynomial_frontier_iff hK).mpr h)

#print axioms core_factor
#print axioms core_pos
#print axioms core_not_three
#print axioms same_core_ratio
#print axioms power_mass_bound
#print axioms fiber_nonempty
#print axioms first_mem
#print axioms first_le
#print axioms frontier_subset
#print axioms first_injective
#print axioms frontier_mass_bounds
#print axioms locked_core_rough
#print axioms residual_frontier_bounds
#print axioms cofinal_frontier_iff
#print axioms polynomial_frontier_iff
#print axioms polynomial_frontier_refutes_divergence
end Erdos460.Acquisition.PowerFiber
