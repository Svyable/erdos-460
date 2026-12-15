import PrimeTicket

namespace Erdos460.LabelMultiplicity
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts Erdos460.PrimeTicket

/-- One legal row per distinct prime label. Several labels may have the
same actual owner; no owner injectivity is required. -/
theorem distinct_label_tickets {n Z R D : Nat} {tau : Nat → Nat}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (qs : List Nat) (hq : qs.Nodup) (r : Nat → Row) (w : Nat → Nat)
    (ht : ∀ q ∈ qs, Legal n Z R tau (r q) q ∧
      (r q).1 ≤ n ∧ (r q).1 * w q ≤ D * (r q).1.log2) :
    R * sumBy w qs ≤ 8 * D * n.log2 := by
  have primes : ∀ q ∈ qs, Prime q := fun q h => (ht q h).1.1
  have hsum (us : List Nat) (hsub : ∀ q ∈ us, q ∈ qs) :
      n * R * sumBy w us ≤ 8 * D * sumBy (fun q => n/q*q.log2) us := by
    induction us with
    | nil => simp [sumBy]
    | cons q us ih =>
      obtain ⟨⟨hp,_,_,hbig,_,_,hsep⟩,hpn,hw⟩ := ht q (hsub q (by simp))
      have hqn : q ≤ n := by
        have hh := Nat.mul_le_mul_right q hR
        rw [Nat.one_mul] at hh
        omega
      rw [sumBy, sumBy, Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add (ticket_floor hp.1 hR (by omega) hsep hqn hw)
        (ih (fun x hx => hsub x (by simp [hx])))
  have hmul := all_multiples qs primes hq n
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n * (R * sumBy w qs) = n * R * sumBy w qs := by rw [Nat.mul_assoc]
    _ ≤ 8 * D * sumBy (fun q => n/q*q.log2) qs := hsum qs (fun _ h => h)
    _ ≤ 8 * D * (n*n.log2) := Nat.mul_le_mul_left _ hmul
    _ = n * (8*D*n.log2) := by ac_rfl

private theorem sumBy_congr (f g : Nat → Nat) (qs : List Nat)
    (h : ∀ q ∈ qs, f q = g q) : sumBy f qs = sumBy g qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [sumBy, h q (by simp), ih (fun r hr => h r (by simp [hr]))]

private theorem sumBy_zero (f : Nat → Nat) (qs : List Nat)
    (h : ∀ q ∈ qs, f q = 0) : sumBy f qs = 0 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [sumBy, h q (by simp), ih (fun r hr => h r (by simp [hr]))]

private theorem sumBy_add (f g : Nat → Nat) (qs : List Nat) :
    sumBy (fun q => f q + g q) qs = sumBy f qs + sumBy g qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [sumBy, ih]; omega

def familyMass (w : Row → Nat) (fibres : Nat → List Row) (qs : List Nat) : Nat :=
  sumBy (fun q => mass w (fun _ => true) (fibres q)) qs

private def headRow : List Row → Row
  | [] => (0,0)
  | r::_ => r

private def headWeight (w : Row → Nat) : List Row → Nat
  | [] => 0
  | r::_ => w r

private theorem head_filter (w : Row → Nat) (fibres : Nat → List Row)
    (qs : List Nat) :
    sumBy (fun q => headWeight w (fibres q))
      (qs.filter (fun q => decide (fibres q ≠ []))) =
      sumBy (fun q => headWeight w (fibres q)) qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases he : fibres q with
    | nil => simpa [he, headWeight, sumBy] using ih
    | cons r rs => simpa [he, headWeight, sumBy] using ih

private theorem heads_bound {n Z R D : Nat} {tau : Nat → Nat}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (qs : List Nat) (hq : qs.Nodup) (w : Row → Nat) (fibres : Nat → List Row)
    (ht : ∀ q ∈ qs, ∀ r ∈ fibres q, Legal n Z R tau r q ∧
      r.1 ≤ n ∧ r.1 * w r ≤ D * r.1.log2) :
    R * sumBy (fun q => headWeight w (fibres q)) qs ≤ 8 * D * n.log2 := by
  let active := qs.filter (fun q => decide (fibres q ≠ []))
  have hh := distinct_label_tickets hn hR hz active
    (List.Pairwise.filter _ hq) (fun q => headRow (fibres q))
    (fun q => headWeight w (fibres q)) (by
      intro q hmem
      have hbase := (List.mem_filter.mp hmem).1
      have hnon : fibres q ≠ [] := of_decide_eq_true (List.mem_filter.mp hmem).2
      cases he : fibres q with
      | nil => exact False.elim (hnon he)
      | cons r rs =>
        simpa only [he, headRow, headWeight] using
          ht q hbase r (by simp [he]))
  simpa only [active, head_filter] using hh

private theorem family_head_tail (w : Row → Nat) (fibres : Nat → List Row)
    (qs : List Nat) :
    familyMass w fibres qs = sumBy (fun q => headWeight w (fibres q)) qs +
      familyMass w (fun q => (fibres q).tail) qs := by
  unfold familyMass
  rw [← sumBy_add]
  apply sumBy_congr
  intro q _
  cases he : fibres q <;> simp [he, mass, headWeight]

/-- K uses per distinct prime label, with the original legal incidence.
No bound on the number of labels sharing one owner is imposed. -/
theorem bounded_label_fibres {n Z R D : Nat} {tau : Nat → Nat}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (qs : List Nat) (hq : qs.Nodup) (w : Row → Nat) (K : Nat)
    (fibres : Nat → List Row)
    (hcap : ∀ q ∈ qs, (fibres q).length ≤ K)
    (ht : ∀ q ∈ qs, ∀ r ∈ fibres q, Legal n Z R tau r q ∧
      r.1 ≤ n ∧ r.1 * w r ≤ D * r.1.log2) :
    R * familyMass w fibres qs ≤ K * (8 * D * n.log2) := by
  induction K generalizing fibres with
  | zero =>
    have hempty : ∀ q ∈ qs, fibres q = [] := by
      intro q hmem
      have hh := hcap q hmem
      cases he : fibres q with
      | nil => rfl
      | cons r rs => simp [he] at hh
    have hz' : familyMass w fibres qs = 0 := by
      apply sumBy_zero
      intro q hmem
      simp [hempty q hmem, mass]
    simp [hz']
  | succ K ih =>
    have hheads := heads_bound hn hR hz qs hq w fibres ht
    have htailcap : ∀ q ∈ qs, ((fibres q).tail).length ≤ K := by
      intro q hmem
      have hh := hcap q hmem
      cases he : fibres q <;> simp [he] at hh ⊢ <;> omega
    have htaillegal : ∀ q ∈ qs, ∀ r ∈ (fibres q).tail,
        Legal n Z R tau r q ∧ r.1 ≤ n ∧ r.1 * w r ≤ D * r.1.log2 := by
      intro q hmem r hr
      apply ht q hmem r
      cases he : fibres q with
      | nil => simp [he] at hr
      | cons a as =>
        have hm : r ∈ as := by simpa [he] using hr
        simp [hm]
    have htail := ih (fibres := fun q => (fibres q).tail) htailcap htaillegal
    rw [family_head_tail, Nat.mul_add, Nat.succ_mul]
    omega

def heavyFamilyMass (w : Row → Nat) (fibres : Nat → List Row)
    (qs : List Nat) (K : Nat) : Nat :=
  sumBy (fun q => if K < (fibres q).length
    then mass w (fun _ => true) (fibres q) else 0) qs

theorem family_heavy_partition (w : Row → Nat) (fibres : Nat → List Row)
    (qs : List Nat) (K : Nat) :
    familyMass w fibres qs =
      familyMass w (fun q => if (fibres q).length ≤ K then fibres q else []) qs +
      heavyFamilyMass w fibres qs K := by
  unfold familyMass heavyFamilyMass
  rw [← sumBy_add]
  apply sumBy_congr
  intro q _
  by_cases h : (fibres q).length ≤ K
  · have hh : ¬ K < (fibres q).length := by omega
    simp [h, hh]
  · have hh : K < (fibres q).length := by omega
    simp [h, hh, mass]

theorem family_heavy_concentration {n Z R D : Nat} {tau : Nat → Nat}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (qs : List Nat) (hq : qs.Nodup) (w : Row → Nat) (K : Nat)
    (fibres : Nat → List Row)
    (ht : ∀ q ∈ qs, ∀ r ∈ fibres q, Legal n Z R tau r q ∧
      r.1 ≤ n ∧ r.1 * w r ≤ D * r.1.log2) :
    R * familyMass w fibres qs ≤ K * (8 * D * n.log2) +
      R * heavyFamilyMass w fibres qs K := by
  let low (q : Nat) := if (fibres q).length ≤ K then fibres q else []
  have hlow := bounded_label_fibres hn hR hz qs hq w K low (by
      intro q _
      by_cases h : (fibres q).length ≤ K <;> simp [low, h]) (by
      intro q hmem r hr
      by_cases h : (fibres q).length ≤ K
      · exact ht q hmem r (by simpa [low, h] using hr)
      · simp [low, h] at hr)
  have hp := family_heavy_partition w fibres qs K
  change familyMass w fibres qs = familyMass w low qs + heavyFamilyMass w fibres qs K at hp
  rw [hp, Nat.mul_add]
  exact Nat.add_le_add_right hlow _

def labelFibres (sigma : Row → Nat) (rows : List Row) (q : Nat) : List Row :=
  rows.filter (fun r => decide (sigma r = q))

private theorem mass_filter (w : Row → Nat) (keep : Row → Bool) (rows : List Row) :
    mass w (fun _ => true) (rows.filter keep) = mass w keep rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih => cases he : keep r <;> simp [he, mass, ih]

/-- Every row is counted exactly once at its original assigned label. -/
theorem assignment_family_exact (w : Row → Nat) (sigma : Row → Nat)
    (rows : List Row) (qs : List Nat) (hq : qs.Nodup)
    (hcomplete : ∀ r ∈ rows, sigma r ∈ qs) :
    familyMass w (labelFibres sigma rows) qs = mass w (fun _ => true) rows := by
  unfold familyMass labelFibres
  simp only [mass_filter]
  change sumBy (load w sigma rows) qs = _
  rw [← cut_partition w sigma rows qs hq]
  apply Nat.le_antisymm
  · apply mass_mono
    intro _ _ _
    rfl
  · apply mass_mono
    intro r hr _
    exact decide_eq_true (hcomplete r hr)

/-- Unconditional retirement for any original legal assignment at one n. -/
theorem bounded_assignment_multiplicity {n Z R D : Nat} {tau : Nat → Nat}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (rows : List Row) (sigma : Row → Nat) (w : Row → Nat)
    (qs : List Nat) (hq : qs.Nodup) (K : Nat)
    (hcomplete : ∀ r ∈ rows, sigma r ∈ qs)
    (hcap : ∀ q ∈ qs, (labelFibres sigma rows q).length ≤ K)
    (ht : ∀ r ∈ rows, Legal n Z R tau r (sigma r) ∧
      r.1 ≤ n ∧ r.1 * w r ≤ D * r.1.log2) :
    R * mass w (fun _ => true) rows ≤ K * (8 * D * n.log2) := by
  have hh := bounded_label_fibres hn hR hz qs hq w K (labelFibres sigma rows) hcap (by
    intro q _ r hr
    obtain ⟨hrow,he⟩ := List.mem_filter.mp hr
    have heq : sigma r = q := of_decide_eq_true he
    simpa only [heq] using ht r hrow)
  rw [assignment_family_exact w sigma rows qs hq hcomplete] at hh
  exact hh

private theorem sumBy_filter (f : Nat → Nat) (P : Nat → Prop) [DecidablePred P]
    (qs : List Nat) :
    sumBy f (qs.filter (fun q => decide (P q))) =
      sumBy (fun q => if P q then f q else 0) qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => by_cases h : P q <;> simp [sumBy, h, ih]

/-- Heavy mass is exactly the original rows whose assigned prime is
used more than K times, not a replacement allocation. -/
theorem heavy_assignment_exact (w : Row → Nat) (sigma : Row → Nat)
    (rows : List Row) (qs : List Nat) (hq : qs.Nodup) (K : Nat)
    (hcomplete : ∀ r ∈ rows, sigma r ∈ qs) :
    heavyFamilyMass w (labelFibres sigma rows) qs K =
      mass w (fun r => decide (K < (labelFibres sigma rows (sigma r)).length)) rows := by
  unfold heavyFamilyMass
  rw [← sumBy_filter]
  simp only [labelFibres, mass_filter]
  change sumBy (load w sigma rows)
    (qs.filter (fun q => decide (K < (labelFibres sigma rows q).length))) = _
  rw [← cut_partition w sigma rows _ (List.Pairwise.filter _ hq)]
  apply Nat.le_antisymm
  · apply mass_mono
    intro r _ h
    exact (List.mem_filter.mp (of_decide_eq_true h)).2
  · apply mass_mono
    intro r hr h
    exact decide_eq_true (List.mem_filter.mpr ⟨hcomplete r hr, h⟩)

/-- Same-endpoint full demand is bounded by low-reuse allowance plus
the original mass carried on repeatedly used prime labels. -/
theorem same_endpoint_heavy_concentration {n Z R D : Nat} {tau : Nat → Nat}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (rows : List Row) (sigma : Row → Nat) (w : Row → Nat)
    (qs : List Nat) (hq : qs.Nodup) (K : Nat)
    (hcomplete : ∀ r ∈ rows, sigma r ∈ qs)
    (ht : ∀ r ∈ rows, Legal n Z R tau r (sigma r) ∧
      r.1 ≤ n ∧ r.1 * w r ≤ D * r.1.log2) :
    R * mass w (fun _ => true) rows ≤ K * (8 * D * n.log2) +
      R * mass w (fun r => decide (K < (labelFibres sigma rows (sigma r)).length)) rows := by
  have hh := family_heavy_concentration hn hR hz qs hq w K (labelFibres sigma rows) (by
    intro q _ r hr
    obtain ⟨hrow,he⟩ := List.mem_filter.mp hr
    have heq : sigma r = q := of_decide_eq_true he
    simpa only [heq] using ht r hrow)
  rw [assignment_family_exact w sigma rows qs hq hcomplete,
    heavy_assignment_exact w sigma rows qs hq K hcomplete] at hh
  exact hh

theorem heavy_partition_control :
    heavyFamilyMass (fun _ => 1)
      (labelFibres (fun r => if r.1 < 10 then 2 else 3) [(5,0),(7,0),(11,0)]) [2,3] 1 = 2 := by
  decide

/-- A large label cannot repeat at different valid slots of one target.
Both the slot cutoff and nontruncation are essential. -/
theorem same_label_target_injective {n J q : Nat} (hq : J < q)
    {r s : Row}
    (hr : r.2 < J ∧ r.2 < n/r.1 ∧ q ∣ cofactor n r.1 r.2)
    (hs : s.2 < J ∧ s.2 < n/s.1 ∧ q ∣ cofactor n s.1 s.2)
    (he : r.1 = s.1) : r = s := by
  rcases r with ⟨p,i⟩
  rcases s with ⟨v,j⟩
  dsimp at hr hs he ⊢
  subst v
  have hij : i = j := by
    by_cases h : i < j
    · exact False.elim (same_prime_two_slots_impossible h hs.2.1
        (by omega : j-i ≤ J) hq hr.2.2 hs.2.2)
    · by_cases h' : j < i
      · exact False.elim (same_prime_two_slots_impossible h' hr.2.1
          (by omega : i-j ≤ J) hq hs.2.2 hr.2.2)
      · omega
  cases hij
  rfl

theorem same_label_targets_nodup {n J q : Nat} (hq : J < q)
    (rows : List Row) (hn : rows.Nodup)
    (hs : ∀ r ∈ rows, r.2 < J ∧ r.2 < n/r.1 ∧ q ∣ cofactor n r.1 r.2) :
    (rows.map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
  intro r s hr hs' hne he
  exact hne (same_label_target_injective hq (hs r hr) (hs s hs') he)

/-- Distinct target multiplicity follows for each original label fibre;
many distinct labels may still share one owner. -/
theorem assigned_targets_nodup {n Z R J : Nat} {tau : Nat → Nat}
    (hJ : J ≤ Z) (rows : List Row) (hrows : rows.Nodup)
    (sigma : Row → Nat)
    (hslots : ∀ r ∈ rows, r.2 < J ∧ r.2 < n/r.1)
    (hlegal : ∀ r ∈ rows, Legal n Z R tau r (sigma r)) (q : Nat) :
    ((labelFibres sigma rows q).map Prod.fst).Nodup := by
  by_cases hq : J < q
  · apply same_label_targets_nodup hq _ (List.Pairwise.filter _ hrows)
    intro r hr
    obtain ⟨hmem,he⟩ := List.mem_filter.mp hr
    have heq : sigma r = q := of_decide_eq_true he
    have hl := hlegal r hmem
    rw [heq] at hl
    exact ⟨(hslots r hmem).1,(hslots r hmem).2,hl.2.2.1⟩
  · have he : labelFibres sigma rows q = [] := by
      cases hls : labelFibres sigma rows q with
      | nil => rfl
      | cons r rs =>
        have hr : r ∈ labelFibres sigma rows q := by simp [hls]
        obtain ⟨hmem,hdec⟩ := List.mem_filter.mp hr
        have heq : sigma r = q := of_decide_eq_true hdec
        have hl := (hlegal r hmem).2.2.2.1
        rw [heq] at hl
        omega
    simp [he]

/-- A heavy assigned label meets more than K distinct target PRIMES.
Primality is an explicit row hypothesis; Legal alone does not supply it. -/
theorem heavy_label_distinct_primes {n Z R J K q : Nat} {tau : Nat → Nat}
    (hJ : J ≤ Z) (rows : List Row) (hrows : rows.Nodup)
    (sigma : Row → Nat)
    (hslots : ∀ r ∈ rows, r.2 < J ∧ r.2 < n/r.1)
    (hlegal : ∀ r ∈ rows, Legal n Z R tau r (sigma r))
    (hprime : ∀ r ∈ rows, Prime r.1)
    (hmany : K < (labelFibres sigma rows q).length) :
    ∃ ps : List Nat, ps.Nodup ∧ K < ps.length ∧
      (∀ p ∈ ps, Prime p) ∧
      (∀ p ∈ ps, ∃ j, (p,j) ∈ rows ∧ sigma (p,j) = q) := by
  refine ⟨(labelFibres sigma rows q).map Prod.fst,
    assigned_targets_nodup hJ rows hrows sigma hslots hlegal q, ?_, ?_, ?_⟩
  · simpa only [List.length_map] using hmany
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact hprime r (List.mem_filter.mp hr).1
  · intro p hp
    obtain ⟨⟨p,j⟩,hr,rfl⟩ := List.mem_map.mp hp
    exact ⟨j,(List.mem_filter.mp hr).1,of_decide_eq_true (List.mem_filter.mp hr).2⟩

#print axioms distinct_label_tickets
#print axioms bounded_label_fibres
#print axioms family_heavy_partition
#print axioms family_heavy_concentration
#print axioms assignment_family_exact
#print axioms bounded_assignment_multiplicity
#print axioms heavy_assignment_exact
#print axioms same_endpoint_heavy_concentration
#print axioms heavy_partition_control
#print axioms same_label_target_injective
#print axioms same_label_targets_nodup
#print axioms assigned_targets_nodup
#print axioms heavy_label_distinct_primes
end Erdos460.LabelMultiplicity
