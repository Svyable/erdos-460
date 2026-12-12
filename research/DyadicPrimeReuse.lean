import PrimeTicket

namespace Erdos460.DyadicPrimeReuse
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts
open Erdos460.PrimeTicket

/-- Sum t successive target-bit buckets, starting at a. -/
def blockSum (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => f a + blockSum f (a+1) t

/-- The geometric tail bound, in exact common integer units.
The hypothesis is a separate cap on EVERY bucket; their number is arbitrary. -/
theorem dyadic_tail (f : Nat → Nat) (C : Nat)
    (h : ∀ m, 2^m*f m ≤ C*m) (a t : Nat) :
    2^a*blockSum f a t ≤ 2*C*(a+1) := by
  induction t generalizing a with
  | zero => simp [blockSum]
  | succ t ih =>
    have hi := ih (a+1)
    have hh := Nat.mul_le_mul_left 2 (h a)
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      2*(2^a*blockSum f a (t+1)) =
          2*(2^a*f a) + 2^(a+1)*blockSum f (a+1) t := by
        rw [blockSum, Nat.mul_add, Nat.mul_add, Nat.pow_succ]
        ac_rfl
      _ ≤ 2*(C*a) + 2*C*(a+1+1) := Nat.add_le_add hh hi
      _ = 2*(2*C*(a+1)) := by
        simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
        omega

private theorem row_sum_bound (w : Row → Nat) (B C : Nat)
    (rows : List Row) (h : ∀ r ∈ rows, B*w r ≤ C) :
    B*mass w (fun _ => true) rows ≤ C*rows.length := by
  induction rows with
  | nil => simp [mass]
  | cons r rs ih =>
    have hh := h r (by simp)
    have hi := ih (fun z hz => h z (by simp [hz]))
    simp only [mass, if_true, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega

/-- A K-row target-bit bucket costs at most D*K*m after multiplication
by 2^m. This keeps repeated labels and shared owners explicitly. -/
theorem bucket_weight {D K m : Nat} (rows : List Row) (w : Row → Nat)
    (hk : rows.length ≤ K)
    (ht : ∀ r ∈ rows, 0 < r.1 ∧ r.1.log2=m ∧ r.1*w r ≤ D*r.1.log2) :
    2^m*mass w (fun _ => true) rows ≤ (D*K)*m := by
  have hh : ∀ r ∈ rows, 2^m*w r ≤ D*m := by
    intro r hr
    obtain ⟨hp,hm,hw⟩ := ht r hr
    have hlo := Nat.log2_self_le (by omega : r.1 ≠ 0)
    rw [hm] at hlo hw
    exact Nat.le_trans (Nat.mul_le_mul_right _ hlo) hw
  calc
    2^m*mass w (fun _ => true) rows ≤ (D*m)*rows.length := row_sum_bound w _ _ rows hh
    _ ≤ (D*m)*K := Nat.mul_le_mul_left _ hk
    _ = (D*K)*m := by ac_rfl

/-- Binary lengths at the separated prime scale, without real logarithms. -/
theorem cutoff_bits {R q : Nat} (hR : 0 < R) (hq : 1 < q) (hRq : R ≤ q) :
    (R*q).log2+1 ≤ 4*q.log2 := by
  have hpos := Nat.mul_pos hR (by omega : 0 < q)
  have hq1 : 1 ≤ q.log2 := (Nat.le_log2 (by omega : q ≠ 0)).mpr (by simp; omega)
  have hqp : q < 2^(q.log2+1) := Nat.lt_log2_self
  have hRp : R < 2^(q.log2+1) := Nat.lt_of_le_of_lt hRq hqp
  have hpow : R*q < 2^(q.log2+1+(q.log2+1)) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hRp hqp
  have hh := (Nat.log2_lt (by omega : R*q ≠ 0)).mpr hpow
  omega

/-- One prime q may serve K rows in EACH dyadic target bucket.
Summing arbitrarily many buckets costs a geometric tail, not their count. -/
theorem prime_bucket_cost {R q D K : Nat} (hR : 0 < R) (hq : 1 < q)
    (hRq : R ≤ q) (fibres : Nat → List Row) (w : Row → Nat) (T : Nat)
    (hcap : ∀ m, (fibres m).length ≤ K)
    (ht : ∀ m, ∀ r ∈ fibres m,
      0 < r.1 ∧ r.1.log2=m ∧ r.1*w r ≤ D*r.1.log2) :
    (R*q)*blockSum (fun m => mass w (fun _ => true) (fibres m)) (R*q).log2 T
      ≤ 16*D*K*q.log2 := by
  let f (m : Nat) := mass w (fun _ => true) (fibres m)
  have hd := dyadic_tail f (D*K) (fun m => bucket_weight (fibres m) w (hcap m) (ht m))
    (R*q).log2 T
  have hpow : R*q ≤ 2*2^(R*q).log2 := by
    have hh : R*q < 2^((R*q).log2+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at hh
    omega
  have hb := cutoff_bits hR hq hRq
  calc
    (R*q)*blockSum f (R*q).log2 T ≤
        (2*2^(R*q).log2)*blockSum f (R*q).log2 T := Nat.mul_le_mul_right _ hpow
    _ = 2*(2^(R*q).log2*blockSum f (R*q).log2 T) := by ac_rfl
    _ ≤ 2*(2*(D*K)*((R*q).log2+1)) := Nat.mul_le_mul_left _ hd
    _ = (4*D*K)*((R*q).log2+1) := by rw [show 4=2*2 by decide]; ac_rfl
    _ ≤ (4*D*K)*(4*q.log2) := Nat.mul_le_mul_left _ hb
    _ = 16*D*K*q.log2 := by rw [show 16=4*4 by decide]; ac_rfl

/-- The complete assigned incidence mass: prime labels may share actual
owner offsets, and each label may have rows in arbitrarily many buckets. -/
def familyMass (R : Nat) (w : Row → Nat) (fibres : Nat → Nat → List Row)
    (T : Nat → Nat) (qs : List Nat) : Nat :=
  sumBy (fun q => blockSum (fun m => mass w (fun _ => true) (fibres q m))
    (R*q).log2 (T q)) qs

/-- Global K-per-(prime,dyadic-bucket) retirement. No factor for the
number of target blocks appears. A label can receive K rows in each
block, so its total number of assigned rows can exceed K. -/
theorem bounded_prime_buckets {n R D K : Nat}
    (hn : 0 < n) (hR : 0 < R) (qs : List Nat) (hnd : qs.Nodup)
    (hq : ∀ q ∈ qs, Prime q ∧ R ≤ q ∧ q ≤ n)
    (fibres : Nat → Nat → List Row) (w : Row → Nat) (T : Nat → Nat)
    (hcap : ∀ q ∈ qs, ∀ m, (fibres q m).length ≤ K)
    (ht : ∀ q ∈ qs, ∀ m, ∀ r ∈ fibres q m,
      0 < r.1 ∧ r.1.log2=m ∧ r.1*w r ≤ D*r.1.log2) :
    R*familyMass R w fibres T qs ≤ 32*D*K*n.log2 := by
  let f (q : Nat) := blockSum (fun m => mass w (fun _ => true) (fibres q m))
    (R*q).log2 (T q)
  have hf (q : Nat) (hmem : q ∈ qs) :
      n*R*f q ≤ 32*D*K*((n/q)*q.log2) := by
    obtain ⟨hp,hRq,hqn⟩ := hq q hmem
    have hc := prime_bucket_cost hR hp.1 hRq (fibres q) w (T q) (hcap q hmem) (ht q hmem)
    have hpos : 0 < q := by have := hp.1; omega
    have hdiv : 1 ≤ n/q := (Nat.le_div_iff_mul_le hpos).mpr (by simpa)
    have h1 := Nat.mul_le_mul_right q hdiv
    rw [Nat.one_mul] at h1
    have h2 := Nat.lt_div_mul_add (a := n) hpos
    have h3 : n ≤ 2*(n/q*q) := by omega
    calc
      n*R*f q ≤ 2*(n/q*q)*R*f q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
      _ = 2*(n/q)*((R*q)*f q) := by ac_rfl
      _ ≤ 2*(n/q)*(16*D*K*q.log2) := Nat.mul_le_mul_left _ hc
      _ = 32*D*K*((n/q)*q.log2) := by rw [show 32=2*16 by decide]; ac_rfl
  have hs (us : List Nat) (hsub : ∀ q ∈ us, q ∈ qs) :
      n*R*sumBy f us ≤ 32*D*K*sumBy (fun q => (n/q)*q.log2) us := by
    induction us with
    | nil => simp [sumBy]
    | cons q us ih =>
      rw [sumBy, sumBy, Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add (hf q (hsub q (by simp)))
        (ih (fun r hr => hsub r (by simp [hr])))
  have ha := all_multiples qs (fun q h => (hq q h).1) hnd n
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n*(R*familyMass R w fibres T qs) = n*R*sumBy f qs := by rw [familyMass, Nat.mul_assoc]
    _ ≤ 32*D*K*sumBy (fun q => (n/q)*q.log2) qs := hs qs (fun _ h => h)
    _ ≤ 32*D*K*(n*n.log2) := Nat.mul_le_mul_left _ ha
    _ = n*(32*D*K*n.log2) := by ac_rfl

private theorem blockSum_add (f g : Nat → Nat) (a T : Nat) :
    blockSum (fun m => f m + g m) a T = blockSum f a T + blockSum g a T := by
  induction T generalizing a with
  | zero => rfl
  | succ T ih => simp only [blockSum, ih]; omega

private theorem blockSum_zero (a T : Nat) : blockSum (fun _ => 0) a T = 0 := by
  induction T generalizing a with
  | zero => rfl
  | succ T ih => simp [blockSum, ih]

private theorem blockSum_single (b W a T : Nat) :
    blockSum (fun m => if b=m then W else 0) a T =
      if a ≤ b ∧ b < a+T then W else 0 := by
  induction T generalizing a with
  | zero => simp [blockSum]
  | succ T ih =>
    by_cases he : b=a
    · subst b
      simp [blockSum, ih]
    · rw [blockSum, if_neg he, Nat.zero_add, ih]
      have hh : (a+1 ≤ b ∧ b < (a+1)+T) ↔ (a ≤ b ∧ b < a+(T+1)) := by omega
      rw [hh]

private theorem mass_filter (w : Row → Nat) (keep : Row → Bool) (rows : List Row) :
    mass w (fun _ => true) (rows.filter keep) = mass w keep rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih => cases he : keep r <;> simp [he, mass, ih]

/-- These are the ORIGINAL assigned rows, filtered by label and target bit.
No alternative owners, labels, or replacement rows enter the transport. -/
def assignedBuckets (sigma : Row → Nat) (rows : List Row) (q m : Nat) : List Row :=
  rows.filter (fun r => decide (sigma r=q ∧ r.1.log2=m))

theorem bucket_partition (w : Row → Nat) (sigma : Row → Nat)
    (rows : List Row) (q a T : Nat) :
    blockSum (fun m => mass w (fun _ => true) (assignedBuckets sigma rows q m)) a T =
      mass w (fun r => decide (sigma r=q ∧ a ≤ r.1.log2 ∧ r.1.log2 < a+T)) rows := by
  simp only [assignedBuckets, mass_filter]
  induction rows with
  | nil => simp [mass, blockSum_zero]
  | cons r rs ih =>
    by_cases he : sigma r=q
    · have hh : (fun m => mass w (fun z => decide (sigma z=q ∧ z.1.log2=m)) (r::rs)) =
          (fun m => (if r.1.log2=m then w r else 0) +
            mass w (fun z => decide (sigma z=q ∧ z.1.log2=m)) rs) := by
        funext m
        simp [mass, he]
      rw [hh, blockSum_add, blockSum_single, ih]
      simp [mass, he]
    · have hh : (fun m => mass w (fun z => decide (sigma z=q ∧ z.1.log2=m)) (r::rs)) =
          (fun m => mass w (fun z => decide (sigma z=q ∧ z.1.log2=m)) rs) := by
        funext m
        simp [mass, he]
      rw [hh, ih]
      simp [mass, he]

private theorem sumBy_congr (f g : Nat → Nat) (qs : List Nat)
    (h : ∀ q ∈ qs, f q=g q) : sumBy f qs=sumBy g qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [sumBy, h q (by simp), ih (fun r hr => h r (by simp [hr]))]

private theorem sumBy_add (f g : Nat → Nat) (qs : List Nat) :
    sumBy (fun q => f q+g q) qs = sumBy f qs+sumBy g qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [sumBy, ih]; omega

/-- Exact assignment conservation across the full finite bucket family. -/
theorem assignment_mass_exact {n R Z : Nat} {tau : Nat → Nat}
    (hR : 0 < R) (w : Row → Nat) (sigma : Row → Nat) (rows : List Row)
    (qs : List Nat) (hnd : qs.Nodup) (hcomplete : ∀ r ∈ rows, sigma r ∈ qs)
    (ht : ∀ r ∈ rows, Legal n Z R tau r (sigma r) ∧ r.1 ≤ n) :
    familyMass R w (assignedBuckets sigma rows) (fun _ => n.log2+1) qs =
      mass w (fun _ => true) rows := by
  have hf (q : Nat) :
      blockSum (fun m => mass w (fun _ => true) (assignedBuckets sigma rows q m))
        (R*q).log2 (n.log2+1) = load w sigma rows q := by
    rw [bucket_partition]
    unfold load
    apply Nat.le_antisymm
    · apply mass_mono
      intro r _ hr
      exact decide_eq_true (of_decide_eq_true hr).1
    · apply mass_mono
      intro r hr hq
      have he : sigma r=q := of_decide_eq_true hq
      obtain ⟨hl,hpn⟩ := ht r hr
      rw [he] at hl
      have hqpos : 0 < q := by have := hl.1.1; omega
      have hprod := Nat.mul_pos hR hqpos
      have hsep := hl.2.2.2.2.2.2
      have hp : r.1 ≠ 0 := by omega
      have hn : n ≠ 0 := by omega
      have hlo : (R*q).log2 ≤ r.1.log2 := (Nat.le_log2 hp).mpr
        (Nat.le_trans (Nat.log2_self_le (by omega : R*q ≠ 0)) (Nat.le_of_lt hsep))
      have hhi : r.1.log2 ≤ n.log2 := (Nat.le_log2 hn).mpr
        (Nat.le_trans (Nat.log2_self_le hp) hpn)
      exact decide_eq_true ⟨he,hlo,by omega⟩
  unfold familyMass
  rw [sumBy_congr _ (load w sigma rows) qs (fun q _ => hf q)]
  rw [← cut_partition w sigma rows qs hnd]
  apply Nat.le_antisymm
  · apply mass_mono
    intro _ _ _
    rfl
  · apply mass_mono
    intro r hr _
    exact decide_eq_true (hcomplete r hr)

/-- Direct actual-assignment theorem: up to K occurrences of q in each
target-bit bucket, with all original labels and owner times unchanged. -/
theorem bounded_assignment_buckets {n Z R D K : Nat} {tau : Nat → Nat}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (rows : List Row) (w : Row → Nat) (sigma : Row → Nat)
    (qs : List Nat) (hnd : qs.Nodup) (hcomplete : ∀ r ∈ rows, sigma r ∈ qs)
    (hused : ∀ q ∈ qs, ∃ r ∈ rows, sigma r=q)
    (hcap : ∀ q ∈ qs, ∀ m, (assignedBuckets sigma rows q m).length ≤ K)
    (ht : ∀ r ∈ rows, Legal n Z R tau r (sigma r) ∧
      r.1 ≤ n ∧ r.1*w r ≤ D*r.1.log2) :
    R*mass w (fun _ => true) rows ≤ 32*D*K*n.log2 := by
  have hh := bounded_prime_buckets hn hR qs hnd (by
      intro q hq
      obtain ⟨r,hr,he⟩ := hused q hq
      obtain ⟨hl,hpn,_⟩ := ht r hr
      rw [he] at hl
      have hR1 := Nat.mul_le_mul_right q hR
      rw [Nat.one_mul] at hR1
      exact ⟨hl.1,by have := hl.2.2.2.1; omega,by have := hl.2.2.2.2.2.2; omega⟩)
    (assignedBuckets sigma rows) w (fun _ => n.log2+1) hcap (by
      intro q _ m r hr
      obtain ⟨hrow,hmatch⟩ := List.mem_filter.mp hr
      have hm : sigma r=q ∧ r.1.log2=m := of_decide_eq_true hmatch
      obtain ⟨hl,_,hw⟩ := ht r hrow
      have hsep := hl.2.2.2.2.2.2
      exact ⟨by omega,hm.2,hw⟩)
  rw [assignment_mass_exact hR w sigma rows qs hnd hcomplete
    (fun r hr => ⟨(ht r hr).1,(ht r hr).2.1⟩)] at hh
  exact hh

def heavyMass (R K : Nat) (w : Row → Nat) (fibres : Nat → Nat → List Row)
    (T : Nat → Nat) (qs : List Nat) : Nat :=
  sumBy (fun q => blockSum (fun m => if K < (fibres q m).length
    then mass w (fun _ => true) (fibres q m) else 0) (R*q).log2 (T q)) qs

theorem heavy_partition (R K : Nat) (w : Row → Nat) (fibres : Nat → Nat → List Row)
    (T : Nat → Nat) (qs : List Nat) :
    familyMass R w fibres T qs =
      familyMass R w (fun q m => if (fibres q m).length ≤ K then fibres q m else []) T qs +
        heavyMass R K w fibres T qs := by
  unfold familyMass heavyMass
  rw [← sumBy_add]
  apply sumBy_congr
  intro q _
  rw [← blockSum_add]
  congr 1
  funext m
  by_cases h : (fibres q m).length ≤ K
  · have hh : ¬ K < (fibres q m).length := by omega
    simp [h,hh]
  · have hh : K < (fibres q m).length := by omega
    simp [h,hh,mass]

/-- After retiring all bucket fibers of size at most K, the original
mass remains except for one global 32DK log2(n)/R allowance.
This is a bound at the same endpoint; no endpoint averaging occurs. -/
theorem heavy_concentration {n R D K : Nat}
    (hn : 0 < n) (hR : 0 < R) (qs : List Nat) (hnd : qs.Nodup)
    (hq : ∀ q ∈ qs, Prime q ∧ R ≤ q ∧ q ≤ n)
    (fibres : Nat → Nat → List Row) (w : Row → Nat) (T : Nat → Nat)
    (ht : ∀ q ∈ qs, ∀ m, ∀ r ∈ fibres q m,
      0 < r.1 ∧ r.1.log2=m ∧ r.1*w r ≤ D*r.1.log2) :
    R*familyMass R w fibres T qs ≤ 32*D*K*n.log2 + R*heavyMass R K w fibres T qs := by
  let low (q m : Nat) := if (fibres q m).length ≤ K then fibres q m else []
  have hh := bounded_prime_buckets hn hR qs hnd hq low w T (by
      intro q _ m
      by_cases h : (fibres q m).length ≤ K <;> simp [low,h]) (by
      intro q hq m r hr
      by_cases h : (fibres q m).length ≤ K
      · exact ht q hq m r (by simpa [low,h] using hr)
      · simp [low,h] at hr)
  have hp := heavy_partition R K w fibres T qs
  change familyMass R w fibres T qs = familyMass R w low T qs + heavyMass R K w fibres T qs at hp
  rw [hp, Nat.mul_add]
  exact Nat.add_le_add_right hh _

/-- The heavy-bucket conclusion on the original same-endpoint assignment.
Only the finite, explicit allowance is removed from its exact total mass. -/
theorem assignment_heavy_concentration {n Z R D K : Nat} {tau : Nat → Nat}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (rows : List Row) (w : Row → Nat) (sigma : Row → Nat)
    (qs : List Nat) (hnd : qs.Nodup) (hcomplete : ∀ r ∈ rows, sigma r ∈ qs)
    (hused : ∀ q ∈ qs, ∃ r ∈ rows, sigma r=q)
    (ht : ∀ r ∈ rows, Legal n Z R tau r (sigma r) ∧
      r.1 ≤ n ∧ r.1*w r ≤ D*r.1.log2) :
    R*mass w (fun _ => true) rows ≤ 32*D*K*n.log2 +
      R*heavyMass R K w (assignedBuckets sigma rows) (fun _ => n.log2+1) qs := by
  have hh := heavy_concentration (K := K) hn hR qs hnd (by
      intro q hq
      obtain ⟨r,hr,he⟩ := hused q hq
      obtain ⟨hl,hpn,_⟩ := ht r hr
      rw [he] at hl
      have hR1 := Nat.mul_le_mul_right q hR
      rw [Nat.one_mul] at hR1
      exact ⟨hl.1,by have := hl.2.2.2.1; omega,by have := hl.2.2.2.2.2.2; omega⟩)
    (assignedBuckets sigma rows) w (fun _ => n.log2+1) (by
      intro q _ m r hr
      obtain ⟨hrow,hmatch⟩ := List.mem_filter.mp hr
      have hm : sigma r=q ∧ r.1.log2=m := of_decide_eq_true hmatch
      obtain ⟨hl,_,hw⟩ := ht r hrow
      have hsep := hl.2.2.2.2.2.2
      exact ⟨by omega,hm.2,hw⟩)
  rw [assignment_mass_exact hR w sigma rows qs hnd hcomplete
    (fun r hr => ⟨(ht r hr).1,(ht r hr).2.1⟩)] at hh
  exact hh

/-- A duplicate-free actual bucket fiber has distinct target values
when the slot width is at most the legal prime cutoff. Thus a heavy
bucket has more than K distinct targets in that same dyadic bucket.
Their primality is supplied separately by the parent target-row premise;
Legal itself asserts primality of the blocker label only. -/
theorem assigned_bucket_targets_nodup {n Z R J : Nat} {tau : Nat → Nat}
    (hJ : J ≤ Z) (rows : List Row) (hnd : rows.Nodup) (sigma : Row → Nat)
    (q m : Nat)
    (ht : ∀ r ∈ rows, r.2 < J ∧ r.2 < n/r.1 ∧ Legal n Z R tau r (sigma r)) :
    ((assignedBuckets sigma rows q m).map Prod.fst).Nodup := by
  have hf : (assignedBuckets sigma rows q m).Nodup := List.Pairwise.filter _ hnd
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hf)
  intro r s hr hs hne he
  obtain ⟨hrowr,hmatchr⟩ := List.mem_filter.mp hr
  obtain ⟨hrows,hmatchs⟩ := List.mem_filter.mp hs
  have hrq := (of_decide_eq_true hmatchr).1
  have hsq := (of_decide_eq_true hmatchs).1
  obtain ⟨hrJ,hrn,hlr⟩ := ht r hrowr
  obtain ⟨hsJ,hsn,hls⟩ := ht s hrows
  rw [hrq] at hlr
  rw [hsq] at hls
  have hq : J < q := Nat.lt_of_le_of_lt hJ hlr.2.2.2.1
  have hdr := hlr.2.2.1
  have hds := hls.2.2.1
  have hslot : r.2=s.2 := by
    by_cases hlt : r.2 < s.2
    · rw [← he] at hsn hds
      exact False.elim (same_prime_two_slots_impossible hlt hsn (by omega) hq hdr hds)
    · by_cases hgt : s.2 < r.2
      · rw [he] at hrn hdr
        exact False.elim (same_prime_two_slots_impossible hgt hrn (by omega) hq hds hdr)
      · omega
  exact hne (Prod.ext he hslot)

#print axioms dyadic_tail
#print axioms bucket_weight
#print axioms cutoff_bits
#print axioms prime_bucket_cost
#print axioms bounded_prime_buckets
#print axioms bucket_partition
#print axioms assignment_mass_exact
#print axioms bounded_assignment_buckets
#print axioms heavy_partition
#print axioms heavy_concentration
#print axioms assignment_heavy_concentration
#print axioms assigned_bucket_targets_nodup
end Erdos460.DyadicPrimeReuse
