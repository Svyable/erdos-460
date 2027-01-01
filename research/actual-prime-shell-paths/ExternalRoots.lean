import PrimeShellPacked
import AffineCarrierObstruction
import ShortOwnerSpacing

/-!
# External roots of the prime-offset graph

The predecessor is the least prime divisor of the translate. Taking unions
counts a target once. With disjoint bands, a predecessor of an external
root in the packet necessarily lies in a different band.
-/

namespace PrimeShellPath

open Finset Erdos460.PathGapBudget

def vertices (n : ℕ) (S : Finset ℕ) := S.biUnion (shell n)

/-- Remove internal targets before taking the union. -/
def roots (n : ℕ) (S : Finset ℕ) :=
  S.biUnion fun A => shell n A \ targets n A

/-- The translate 1 is rough even though its least-factor sentinel is 1. -/
def blocked (n t : ℕ) : Prop := n - t ≠ 1 ∧ pred n t < t

instance (n t : ℕ) : Decidable (blocked n t) := by unfold blocked; infer_instance

def external (n : ℕ) (S : Finset ℕ) := (roots n S).filter (blocked n)
def survivors (n : ℕ) (S : Finset ℕ) := (roots n S).filter (fun t => ¬ blocked n t)
def cross (n : ℕ) (S : Finset ℕ) :=
  (external n S).filter fun t => pred n t ∈ vertices n S
def outside (n : ℕ) (S : Finset ℕ) :=
  (external n S).filter fun t => pred n t ∉ vertices n S

/-- The predecessor lies below a witnessing shell and does not divide n. -/
theorem external_spec {n t : ℕ} {S : Finset ℕ}
    (hS : ∀ A ∈ S, 3 ≤ A ∧ 2 * A ≤ n) (ht : t ∈ external n S) :
    (∃ A ∈ S, t ∈ shell n A ∧ pred n t < A) ∧
    3 ≤ t ∧ t < n ∧ t.Prime ∧ (pred n t).Prime ∧ pred n t < t ∧
    pred n t ∣ n - t ∧ ¬ pred n t ∣ n := by
  obtain ⟨hr, hne, hlt⟩ := mem_filter.mp ht
  obtain ⟨A, hA, ha⟩ := mem_biUnion.mp hr
  obtain ⟨hs, hnt⟩ := mem_sdiff.mp ha
  obtain ⟨hlo, hhi, hp, _⟩ := shell_mem hs
  obtain ⟨h₁, h₂⟩ := hS A hA
  have hq : (pred n t).Prime := Nat.minFac_prime hne
  have hd : pred n t ∣ n - t := Nat.minFac_dvd _
  have hsmall : pred n t < A := lt_of_not_ge fun h => hnt (mem_filter.mpr ⟨hs, h, hlt⟩)
  refine ⟨⟨A, hA, hs, hsmall⟩, by omega, by omega, hp, hq, hlt, hd, ?_⟩
  intro h
  have hdiv := Nat.dvd_sub h hd
  rw [show n - (n - t) = t by omega] at hdiv
  exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv)

/-- Precisely the rough offsets in the chosen prime shells survive. -/
theorem mem_survivors_iff {n t : ℕ} {S : Finset ℕ}
    (hS : ∀ A ∈ S, 3 ≤ A ∧ 2 * A ≤ n) :
    t ∈ survivors n S ↔ t ∈ vertices n S ∧ RoughOffset n t := by
  constructor
  · intro ht
    obtain ⟨hr, hb⟩ := mem_filter.mp ht
    obtain ⟨A, hA, ha⟩ := mem_biUnion.mp hr
    have hs := (mem_sdiff.mp ha).1
    obtain ⟨hlo, hhi, _, hnd⟩ := shell_mem hs
    obtain ⟨h₁, h₂⟩ := hS A hA
    refine ⟨mem_biUnion.mpr ⟨A, hA, hs⟩, by omega, by omega, ?_⟩
    intro q hq hqt hd
    have hne : n - t ≠ 1 := by
      intro he
      rw [he] at hd
      exact hq.not_dvd_one hd
    have hlt : q < t := lt_of_le_of_ne hqt fun he => by
      subst q
      have hh := Nat.dvd_add hd (dvd_refl t)
      rw [Nat.sub_add_cancel (by omega : t ≤ n)] at hh
      exact hnd hh
    exact hb ⟨hne, lt_of_le_of_lt (Nat.minFac_le_of_dvd hq.two_le hd) hlt⟩
  · rintro ⟨hv, hr⟩
    obtain ⟨A, hA, hs⟩ := mem_biUnion.mp hv
    have hnb : ¬ blocked n t := fun h =>
      hr.2.2 _ (Nat.minFac_prime h.1) h.2.le (Nat.minFac_dvd _)
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨A, hA, mem_sdiff.mpr ⟨hs, ?_⟩⟩, hnb⟩
    intro ht
    obtain ⟨_, hle, hlt⟩ := target_mem ht
    apply hnb
    refine ⟨?_, hlt⟩
    intro he
    have := (hS A hA).1
    simp [pred, he] at hle
    omega

/-- Exact same-endpoint accounting, including for reciprocal weights. -/
theorem root_accounting (n : ℕ) (S : Finset ℕ) {M : Type*} [AddCommMonoid M]
    (w : ℕ → M) :
    ∑ t ∈ roots n S, w t = (∑ t ∈ cross n S, w t) +
      (∑ t ∈ outside n S, w t) + ∑ t ∈ survivors n S, w t := by
  unfold cross outside
  rw [sum_filter_add_sum_filter_not]
  exact (sum_filter_add_sum_filter_not (roots n S) (blocked n) w).symm

/-- The reflection alternative applies because this graph uses actual least
divisors. Equality in the second branch cannot be dropped. -/
theorem external_reflection {n t : ℕ} {S : Finset ℕ}
    (hS : ∀ A ∈ S, 3 ≤ A ∧ 2 * A ≤ n) (ht : t ∈ external n S) :
    n = pred n t + t ∨ pred n t * (pred n t + 1) ≤ n - (t - pred n t) := by
  obtain ⟨_, _, htn, _, hp, hlt, hd, _⟩ := external_spec hS ht
  exact least_owner_square_or_reflection hp.one_lt hlt htn hd
    (fun _ hq hqd => Nat.minFac_le_of_dvd hq hqd)

def gap (n t : ℕ) := t - pred n t

theorem external_odd {n t : ℕ} {S : Finset ℕ} (he : 2 ∣ n)
    (hS : ∀ A ∈ S, 3 ≤ A ∧ 2 * A ≤ n) (ht : t ∈ external n S) :
    pred n t % 2 = 1 ∧ gap n t % 2 = 0 := by
  obtain ⟨_, ht3, _, hp, hq, hlt, _, hnd⟩ := external_spec hS ht
  have hp' := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hq' := hq.mod_two_eq_one_iff_ne_two.mpr (fun h => hnd (h.symm ▸ he))
  unfold gap
  omega

private theorem pred_inj_gap {n g : ℕ} {T : Finset ℕ}
    (hlt : ∀ t ∈ T, pred n t < t) (hg : ∀ t ∈ T, gap n t = g) :
    Set.InjOn (pred n) ↑T := by
  intro t ht u hu h
  have a := hg t ht
  have b := hg u hu
  have c := hlt t ht
  have d := hlt u hu
  unfold gap at a b
  omega

/-- Even after pooling bands, each distinct precursor in a single gap
costs one odd prime factor. The factor 2 is unavailable to the packet. -/
theorem external_gap_dvd {n g : ℕ} {S T : Finset ℕ} (he : 2 ∣ n)
    (hS : ∀ A ∈ S, 3 ≤ A ∧ 2 * A ≤ n) (hT : T ⊆ external n S)
    (hg : ∀ t ∈ T, gap n t = g) (h₀ : g % 2 = 0) (hgn : g < n) :
    2 * (∏ t ∈ T, pred n t) ∣ n - g := by
  let F := T.image (pred n)
  have hi := pred_inj_gap (fun t ht => (external_spec hS (hT ht)).2.2.2.2.2.1) hg
  have h2 : 2 ∉ F := by
    intro h
    obtain ⟨t, ht, hq⟩ := mem_image.mp h
    have := (external_odd he hS (hT ht)).1
    omega
  have hsub : insert 2 F ⊆ (n - g).primeFactors := by
    intro q hq
    rcases mem_insert.mp hq with rfl | h
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, by omega⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
      obtain ⟨_, _, htn, _, hp, hlt, hd, _⟩ := external_spec hS (hT ht)
      have hdiv : pred n t ∣ n - gap n t := gap_dvd hlt.le htn.le hd
      rw [hg t ht] at hdiv
      exact Nat.mem_primeFactors.mpr ⟨hp, hdiv, by omega⟩
  have hd : (∏ q ∈ insert 2 F, q) ∣ n - g :=
    (prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
  rw [prod_insert h2, show (∏ q ∈ F, q) = ∏ t ∈ T, pred n t from prod_image hi] at hd
  exact hd

/-- Distinct odd numbers starting at L must grow by at least two per step. -/
theorem odd_staircase (F : Finset ℕ) (L : ℕ)
    (hF : ∀ q ∈ F, L ≤ q ∧ q % 2 = 1) :
    (∏ i ∈ range F.card, (L + 2 * i)) ≤ ∏ q ∈ F, q := by
  induction F using Finset.induction_on_min generalizing L with
  | empty => simp
  | insert a F ha ih =>
    have hn : a ∉ F := fun h => (ha a h).false
    obtain ⟨hL, hodd⟩ := hF a (mem_insert_self _ _)
    have htail : ∀ q ∈ F, L + 2 ≤ q ∧ q % 2 = 1 := by
      intro q hq
      have ho := (hF q (mem_insert_of_mem hq)).2
      have := ha q hq
      omega
    rw [card_insert_of_notMem hn, prod_insert hn, prod_range_succ', mul_comm a]
    simp only [mul_zero, add_zero]
    apply Nat.mul_le_mul _ hL
    refine le_trans ?_ (ih _ htail)
    exact Finset.prod_le_prod (fun i _ => by omega)

/-- A rank-sensitive replacement for a power bound. The same statement
works for the part of the gap above any target cutoff L. -/
theorem external_gap_staircase {n g L : ℕ} {S T : Finset ℕ} (he : 2 ∣ n)
    (hS : ∀ A ∈ S, 3 ≤ A ∧ 2 * A ≤ n) (hT : T ⊆ external n S)
    (hg : ∀ t ∈ T, gap n t = g) (hL : ∀ t ∈ T, L ≤ t) (hne : T.Nonempty) :
    2 * (∏ i ∈ range T.card, (max 3 (L - g) + 2 * i)) ≤ n - g := by
  obtain ⟨t, ht⟩ := hne
  have h₀ := (external_odd he hS (hT ht)).2
  rw [hg t ht] at h₀
  have hgn : g < n := by
    have hh := (external_spec hS (hT ht)).2.2.1
    rw [← hg t ht]
    unfold gap
    omega
  have hi := pred_inj_gap (fun t ht => (external_spec hS (hT ht)).2.2.2.2.2.1) hg
  have hl := odd_staircase (T.image (pred n)) (max 3 (L - g)) (by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
    have ho := (external_odd he hS (hT hu)).1
    have hp := (external_spec hS (hT hu)).2.2.2.2.1.two_le
    have hv := hL u hu
    have hg' := hg u hu
    unfold gap at hg'
    omega)
  rw [card_image_iff.mpr hi, prod_image hi] at hl
  exact (Nat.mul_le_mul_left 2 hl).trans
    (Nat.le_of_dvd (by omega) (external_gap_dvd he hS hT hg h₀ hgn))

/-- One factor of n-g per occupied gap, regardless of how many selected
shells meet it. The product on the left counts a repeated prime once per
target. One may take T to be exactly the external roots with gap ≤ 2H. -/
theorem pooled_external_dvd {n : ℕ} {S T : Finset ℕ} (he : 2 ∣ n)
    (hS : ∀ A ∈ S, 3 ≤ A ∧ 2 * A ≤ n) (hT : T ⊆ external n S) :
    2 ^ (T.image (gap n)).card * (∏ t ∈ T, pred n t) ∣
      ∏ g ∈ T.image (gap n), (n - g) := by
  have hm : ∀ t ∈ T, gap n t ∈ T.image (gap n) := fun _ ht => mem_image_of_mem _ ht
  rw [← prod_fiberwise_of_maps_to hm (pred n), ← prod_const, ← prod_mul_distrib]
  apply prod_dvd_prod_of_dvd
  intro g h
  obtain ⟨t, ht, rfl⟩ := mem_image.mp h
  have htn := (external_spec hS (hT ht)).2.2.1
  exact external_gap_dvd he hS ((filter_subset _ T).trans hT)
    (fun _ hu => (mem_filter.mp hu).2) (external_odd he hS (hT ht)).2
    (by unfold gap; omega)

/-- Subtract the external population from the packed path estimate. To
obtain a positive survivor count, the inferred root count must first
exceed this cost. The sharp example shows the entire cost can be due. -/
theorem packed_survivor_bound (n A B q : ℕ) (hA : 3 ≤ A) (hn : 2 * A ≤ n)
    (hpow : n < A ^ (B + 1)) :
    2 * ((q : ℤ) + 1) * ((shell n A).card : ℤ) -
      (B : ℤ) * q * ((q : ℤ) + 1) -
      ((external n {A}).card : ℤ) * (A + 2 * (q : ℤ) + 1) ≤
      ((survivors n {A}).card : ℤ) * (A + 2 * (q : ℤ) + 1) := by
  have hsub : targets n A ⊆ shell n A := filter_subset _ _
  have hle := card_le_card hsub
  have hcard : (external n {A}).card + (survivors n {A}).card =
      (shell n A).card - (targets n A).card := by
    unfold external survivors
    rw [card_filter_add_card_filter_not]
    simp [roots, card_sdiff_of_subset hsub]
  have hc : ((external n {A}).card : ℤ) + (survivors n {A}).card =
      ((shell n A).card : ℤ) - (targets n A).card := by omega
  have h := actual_shell_packed n A B q hA hn hpow
  rw [Nat.cast_sub hle] at h
  linarith only [h, congrArg (fun x : ℤ => x * (A + 2 * (q : ℤ) + 1)) hc]

end PrimeShellPath

#print axioms PrimeShellPath.packed_survivor_bound
#print axioms PrimeShellPath.external_spec
#print axioms PrimeShellPath.mem_survivors_iff
#print axioms PrimeShellPath.root_accounting
#print axioms PrimeShellPath.external_reflection
#print axioms PrimeShellPath.external_odd
#print axioms PrimeShellPath.external_gap_dvd
#print axioms PrimeShellPath.odd_staircase
#print axioms PrimeShellPath.external_gap_staircase
#print axioms PrimeShellPath.pooled_external_dvd
