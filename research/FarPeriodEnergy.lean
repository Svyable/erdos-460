import PrimeReuseCore
import CoreCorridorFalsifier

/-! One global capacity per actual owner; a quadratic far-period charge for
same-label collisions. All arithmetic below is in common integer units.
The translated-window and real logarithmic estimates are separate. -/
namespace Erdos460.FarPeriodEnergy
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts
open Erdos460.PrimeTicket Erdos460.PrimeReuseCore

set_option autoImplicit false

def far (period : Row → Nat) (T : Nat) (r s : Row) : Bool :=
  decide (period r + T ≤ period s ∨ period s + T ≤ period r)

def nearMass (w : Row → Nat) (period : Row → Nat) (T : Nat)
    (rs : List Row) (r : Row) : Nat :=
  rowSum w (rs.filter (fun s => !far period T r s))

def farMass (w : Row → Nat) (period : Row → Nat) (T : Nat)
    (rs : List Row) (r : Row) : Nat :=
  rowSum w (rs.filter (far period T r))

def farEnergy (w : Row → Nat) (period : Row → Nat) (T : Nat)
    (rs : List Row) : Nat :=
  rowSum (fun r => w r * farMass w period T rs r) rs

theorem rowSum_le (f g : Row → Nat) (rs : List Row)
    (h : ∀ r ∈ rs, f r ≤ g r) : rowSum f rs ≤ rowSum g rs := by
  induction rs with
  | nil => simp [rowSum]
  | cons r rs ih =>
    exact Nat.add_le_add (h r (by simp)) (ih (fun s hs => h s (by simp [hs])))

theorem rowSum_mul_right (w : Row → Nat) (rs : List Row) (c : Nat) :
    rowSum (fun r => w r * c) rs = rowSum w rs * c := by
  induction rs with
  | nil => simp [rowSum]
  | cons r rs ih => simp only [rowSum, ih, Nat.add_mul]

theorem near_far_split (w : Row → Nat) (period : Row → Nat) (T : Nat)
    (rs : List Row) (r : Row) :
    rowSum w rs = farMass w period T rs r + nearMass w period T rs r :=
  rowSum_split w (far period T r) rs

/-- All ordered pairs at distance at least T, not just pairs from a
chosen convenient window. No distinctness assumption on the list. -/
theorem far_energy_lower (w : Row → Nat) (period : Row → Nat)
    (T M : Nat) (rs : List Row)
    (hnear : ∀ r ∈ rs, nearMass w period T rs r ≤ M) :
    rowSum w rs * (rowSum w rs - M) ≤ farEnergy w period T rs := by
  have hh : ∀ r ∈ rs, rowSum w rs - M ≤ farMass w period T rs r := by
    intro r hr
    have h := near_far_split w period T rs r
    have hm := hnear r hr
    omega
  have hs := rowSum_le (fun r => w r * (rowSum w rs - M))
    (fun r => w r * farMass w period T rs r) rs
    (fun r hr => Nat.mul_le_mul_left (w r) (hh r hr))
  rw [rowSum_mul_right] at hs
  exact hs

theorem far_energy_square (w : Row → Nat) (period : Row → Nat)
    (T M : Nat) (rs : List Row)
    (hnear : ∀ r ∈ rs, nearMass w period T rs r ≤ M) :
    (rowSum w rs - M) * (rowSum w rs - M) ≤ farEnergy w period T rs := by
  exact Nat.le_trans
    (Nat.mul_le_mul_right (rowSum w rs - M) (Nat.sub_le _ _))
    (far_energy_lower w period T M rs hnear)

/-- A scaled linear form of the quadratic certificate. C is a positive
label tariff; E must cover the energy divided by C. -/
theorem far_energy_tariff (w : Row → Nat) (period : Row → Nat)
    (T M C E : Nat) (rs : List Row) (hc : 0 < C)
    (hnear : ∀ r ∈ rs, nearMass w period T rs r ≤ M)
    (he : farEnergy w period T rs ≤ C*E) :
    rowSum w rs ≤ M+C+E := by
  have hsq := Nat.le_trans (far_energy_square w period T M rs hnear) he
  by_cases h : rowSum w rs - M ≤ C
  · omega
  · have hle : C ≤ rowSum w rs - M := by omega
    have hp := Nat.le_trans (Nat.mul_le_mul_right (rowSum w rs - M) hle) hsq
    have hcancel := Nat.le_of_mul_le_mul_left hp hc
    omega

theorem sumBy_le (f g : Nat → Nat) (qs : List Nat)
    (h : ∀ q ∈ qs, f q ≤ g q) : sumBy f qs ≤ sumBy g qs := by
  induction qs with
  | nil => simp [sumBy]
  | cons q qs ih =>
    exact Nat.add_le_add (h q (by simp)) (ih (fun r hr => h r (by simp [hr])))

theorem sumBy_add (f g : Nat → Nat) (qs : List Nat) :
    sumBy (fun q => f q + g q) qs = sumBy f qs + sumBy g qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [sumBy,ih]; omega

theorem sumBy_mul_left (f : Nat → Nat) (qs : List Nat) (c : Nat) :
    sumBy (fun q => c*f q) qs = c*sumBy f qs := by
  induction qs with
  | nil => simp [sumBy]
  | cons q qs ih => simp only [sumBy,ih,Nat.mul_add]

theorem mapped_mass (f : Nat → Nat) (pick : Nat → Bool) (qs : List Nat) :
    mass (fun r => f r.1) (fun r => pick r.1)
      (qs.map (fun q => (q,0))) = sumBy f (qs.filter pick) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases h : pick q <;> simp [List.map, List.filter, mass, sumBy, h, ih]

theorem owner_fibre_partition (qs bs : List Nat) (tau f : Nat → Nat)
    (hbs : bs.Nodup) (hmem : ∀ q ∈ qs, tau q ∈ bs) :
    sumBy f qs = sumBy (fun b =>
      sumBy f (qs.filter (fun q => decide (tau q = b)))) bs := by
  have hleft := mapped_mass f (fun q => decide (tau q ∈ bs)) qs
  have hfilter : qs.filter (fun q => decide (tau q ∈ bs)) = qs := by
    apply List.filter_eq_self.mpr
    intro q hq
    exact decide_eq_true (hmem q hq)
  rw [hfilter] at hleft
  have hh := cut_partition (fun r => f r.1) (fun r => tau r.1)
    (qs.map (fun q => (q,0))) bs hbs
  rw [hleft] at hh
  unfold load at hh
  have he : (fun b => mass (fun r => f r.1) (fun r => decide (tau r.1=b))
      (qs.map (fun q => (q,0)))) =
      (fun b => sumBy f (qs.filter (fun q => decide (tau q=b)))) := by
    funext b
    exact mapped_mass f (fun q => decide (tau q=b)) qs
  rw [he] at hh
  exact hh

/-- Unlike splitting by labels, this budget pays each selected offset
once. Arbitrarily many distinct labels can share that offset. -/
theorem actual_owner_label_tariff {n A : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (qs bs : List Nat) (cap cost : Nat → Nat)
    (hqs : qs.Nodup) (hbs : bs.Nodup)
    (hp : ∀ q ∈ qs, Prime q)
    (hb : ∀ b ∈ bs, 0 < b ∧ b < n)
    (hmem : ∀ q ∈ qs, tau q ∈ bs)
    (hcap : ∀ q ∈ qs, tau q * cap q ≤ A*q.log2)
    (hcost : ∀ b ∈ bs, A ≤ b*cost b) :
    sumBy cap qs ≤ n.log2 * sumBy cost bs := by
  rw [owner_fibre_partition qs bs tau cap hbs hmem]
  have hf : ∀ b ∈ bs, sumBy cap (qs.filter (fun q => decide (tau q=b)))
      ≤ n.log2*cost b := by
    intro b hb'
    let ps := qs.filter (fun q => decide (tau q=b))
    have hps : ∀ q ∈ ps, q ∈ qs ∧ tau q=b := by
      intro q hq
      obtain ⟨hm,he⟩ := List.mem_filter.mp hq
      exact ⟨hm,of_decide_eq_true he⟩
    have hd : ∀ q ∈ ps, q ∣ n-b := by
      intro q hq
      obtain ⟨hm,he⟩ := hps q hq
      have hi := h.incidence q (hp q hm) (by rw [he]; exact (hb b hb').2)
      rwa [he] at hi
    have hfilter : ps.filter (fun q => decide (q ∣ n-b)) = ps := by
      apply List.filter_eq_self.mpr
      intro q hq
      exact decide_eq_true (hd q hq)
    have hbits := divisor_bits ps (show 0 < n-b by have := (hb b hb').2; omega)
      (fun q hq => hp q (hps q hq).1) (List.Pairwise.filter _ hqs)
    rw [hfilter] at hbits
    have hnz : n ≠ 0 := by have := (hb b hb').2; omega
    have hlog : (n-b).log2 ≤ n.log2 :=
      (Nat.le_log2 hnz).mpr
        (Nat.le_trans (Nat.log2_self_le (by have := (hb b hb').2; omega))
          (Nat.sub_le n b))
    have hpoint : ∀ q ∈ ps, cap q ≤ cost b*q.log2 := by
      intro q hq
      obtain ⟨hm,he⟩ := hps q hq
      have h1 := hcap q hm
      rw [he] at h1
      have h2 := Nat.mul_le_mul_right q.log2 (hcost b hb')
      have h3 : b*cap q ≤ b*(cost b*q.log2) := by
        rw [← Nat.mul_assoc]
        exact Nat.le_trans h1 h2
      exact Nat.le_of_mul_le_mul_left h3 (hb b hb').1
    calc
      sumBy cap ps ≤ sumBy (fun q => cost b*q.log2) ps :=
        sumBy_le cap _ ps hpoint
      _ = cost b * sumBy Nat.log2 ps := sumBy_mul_left _ _ _
      _ ≤ cost b * n.log2 := Nat.mul_le_mul_left _ (Nat.le_trans hbits hlog)
      _ = n.log2 * cost b := Nat.mul_comm _ _
  calc
    _ ≤ sumBy (fun b => n.log2*cost b) bs := sumBy_le _ _ bs hf
    _ = _ := sumBy_mul_left _ _ _

def actualPeriod (n : Nat) (tau : Nat → Nat) (q : Nat) (r : Row) : Nat :=
  (hit n r.1 r.2 - tau q)/q

theorem actual_period_exact {n Z R : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) {q : Nat} {r : Row}
    (hj : r.2 < n/r.1) (ha : hit n r.1 r.2 < n)
    (hl : Legal n Z R tau r q) :
    0 < actualPeriod n tau q r ∧
    hit n r.1 r.2 = tau q + actualPeriod n tau q r*q := by
  have hd := legal_owner_progression h hj ha hl
  have ht := hl.2.2.2.2.2.1
  have hmul : actualPeriod n tau q r*q = hit n r.1 r.2 - tau q := by
    exact Nat.div_mul_cancel hd
  constructor
  · by_cases hz : actualPeriod n tau q r = 0
    · rw [hz, Nat.zero_mul] at hmul
      omega
    · omega
  · omega

/-- The far-pair condition imposes an actual separation of offsets,
not merely a difference in slots or in primary-prime labels. -/
theorem far_actual_gap {n Z R T q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) {r s : Row}
    (hr : r.2 < n/r.1) (hs : s.2 < n/s.1)
    (har : hit n r.1 r.2 < n) (has : hit n s.1 s.2 < n)
    (hlr : Legal n Z R tau r q) (hls : Legal n Z R tau s q)
    (hf : far (actualPeriod n tau q) T r s = true) :
    hit n r.1 r.2 + T*q ≤ hit n s.1 s.2 ∨
    hit n s.1 s.2 + T*q ≤ hit n r.1 r.2 := by
  have h1 := (actual_period_exact h hr har hlr).2
  have h2 := (actual_period_exact h hs has hls).2
  have hh : actualPeriod n tau q r + T ≤ actualPeriod n tau q s ∨
      actualPeriod n tau q s + T ≤ actualPeriod n tau q r :=
    of_decide_eq_true hf
  rcases hh with hh|hh
  · left
    have hm := Nat.mul_le_mul_right q hh
    rw [Nat.add_mul] at hm
    omega
  · right
    have hm := Nat.mul_le_mul_right q hh
    rw [Nat.add_mul] at hm
    omega

def assigned (rows : List Row) (sigma : Row → Nat) (q : Nat) : List Row :=
  rows.filter (fun r => decide (sigma r=q))

theorem mass_filter_eq (w : Row → Nat) (f : Row → Bool) (rows : List Row) :
    mass w f rows = rowSum w (rows.filter f) := by
  induction rows with
  | nil => rfl
  | cons r rs ih => cases hf : f r <;> simp [mass,rowSum,List.filter,hf,ih]

/-- Finite apex: complete row mass is controlled by shifted local windows,
actual-owner divisor tariffs and same-label far-pair energy. The supplied
assignment is legal; no injectivity of labels into owners is assumed. -/
theorem actual_far_energy_bridge {n Z R T A : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rows : List Row) (sigma : Row → Nat)
    (w : Row → Nat) (qs bs : List Nat) (windowCap cap energy cost : Nat → Nat)
    (hqs : qs.Nodup) (hbs : bs.Nodup)
    (hp : ∀ q ∈ qs, Prime q)
    (hb : ∀ b ∈ bs, 0 < b ∧ b < n)
    (hmem : ∀ q ∈ qs, tau q ∈ bs)
    (hcover : ∀ r ∈ rows, sigma r ∈ qs ∧ Legal n Z R tau r (sigma r))
    (hcap0 : ∀ q ∈ qs, 0 < cap q)
    (hcap : ∀ q ∈ qs, tau q * cap q ≤ A*q.log2)
    (hcost : ∀ b ∈ bs, A ≤ b*cost b)
    (hnear : ∀ q ∈ qs, ∀ r ∈ assigned rows sigma q,
      nearMass w (actualPeriod n tau q) T (assigned rows sigma q) r ≤ windowCap q)
    (he : ∀ q ∈ qs,
      farEnergy w (actualPeriod n tau q) T (assigned rows sigma q) ≤ cap q*energy q) :
    rowSum w rows ≤ sumBy windowCap qs + n.log2*sumBy cost bs + sumBy energy qs := by
  have hpart := cut_partition w sigma rows qs hqs
  unfold load at hpart
  rw [mass_filter_eq] at hpart
  have hfilter : rows.filter (fun r => decide (sigma r ∈ qs)) = rows := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact decide_eq_true (hcover r hr).1
  rw [hfilter] at hpart
  have hh : (fun q => mass w (fun r => decide (sigma r=q)) rows) =
      (fun q => rowSum w (assigned rows sigma q)) := by
    funext q
    exact mass_filter_eq w _ rows
  rw [hh] at hpart
  have hsum := sumBy_le (fun q => rowSum w (assigned rows sigma q))
    (fun q => windowCap q+cap q+energy q) qs
    (fun q hq => far_energy_tariff w (actualPeriod n tau q) T
      (windowCap q) (cap q) (energy q) (assigned rows sigma q) (hcap0 q hq)
      (hnear q hq) (he q hq))
  rw [sumBy_add, sumBy_add, ← hpart] at hsum
  have htariff := actual_owner_label_tariff h qs bs cap cost hqs hbs hp hb hmem hcap hcost
  omega

/-- A translated windowCap window cannot be replaced by the initial short
period window. These are the actual n106 two-target core periods. -/
theorem shifted_window_falsifier :
    let rs : List Row := [(13,1),(11,2)]
    let k : Row → Nat := fun r => if r.1=13 then 2 else 4
    rowSum (fun _ => 1) (rs.filter (fun r => decide (k r ≤ 1))) = 0 ∧
    nearMass (fun _ => 1) k 3 rs (13,1) = 2 ∧
    farEnergy (fun _ => 1) k 3 rs = 0 ∧
    farEnergy (fun _ => 1) k 2 rs = 2 := by decide


/-- Filtering away rows never increases any nonnegative mass. -/
theorem rowSum_filter_le (w : Row → Nat) (rs : List Row) (f : Row → Bool) :
    rowSum w (rs.filter f) ≤ rowSum w rs := by
  induction rs with
  | nil => simp [rowSum]
  | cons r rs ih => cases hf : f r <;> simp [List.filter,rowSum,hf] <;> omega

theorem inner_filter_le (w : Row → Nat) (rs : List Row)
    (f g : Row → Bool) :
    rowSum w ((rs.filter f).filter g) ≤ rowSum w (rs.filter g) := by
  induction rs with
  | nil => simp [rowSum]
  | cons r rs ih =>
    cases hf : f r <;> cases hg : g r <;>
      simp [List.filter,rowSum,hf,hg] at ih ⊢ <;> omega

theorem nearMass_filter_le (w : Row → Nat) (period : Row → Nat) (T : Nat)
    (rs : List Row) (f : Row → Bool) (r : Row) :
    nearMass w period T (rs.filter f) r ≤ nearMass w period T rs r :=
  inner_filter_le w rs f (fun s => !far period T r s)

theorem farEnergy_filter_le (w : Row → Nat) (period : Row → Nat) (T : Nat)
    (rs : List Row) (f : Row → Bool) :
    farEnergy w period T (rs.filter f) ≤ farEnergy w period T rs := by
  unfold farEnergy
  calc
    rowSum (fun r => w r * farMass w period T (rs.filter f) r) (rs.filter f)
      ≤ rowSum (fun r => w r * farMass w period T rs r) (rs.filter f) :=
        rowSum_le _ _ _ (fun r _ =>
          Nat.mul_le_mul_left (w r) (inner_filter_le w rs f (far period T r)))
    _ ≤ _ := rowSum_filter_le _ _ _

/-- Legal target rows with genuinely separated periods are distinct
primary primes, as long as the slot window is smaller than the label. -/
theorem far_distinct_targets {n Z R T J q : Nat} {tau : Nat → Nat}
    {r s : Row} (hJ : J < q) (hT : 0 < T)
    (hrJ : r.2 < J) (hsJ : s.2 < J)
    (hr : r.2 < n/r.1) (hs : s.2 < n/s.1)
    (hlr : Legal n Z R tau r q) (hls : Legal n Z R tau s q)
    (hf : far (actualPeriod n tau q) T r s = true) :
    r.1 ≠ s.1 := by
  rcases r with ⟨p,i⟩
  rcases s with ⟨v,j⟩
  change p ≠ v
  intro he
  subst v
  have hi := hlr.2.2.1
  have hj := hls.2.2.1
  have hEq : i=j := by
    by_cases hij : i<j
    · exact False.elim (same_prime_two_slots_impossible hij hs
        (by omega : j-i≤J) hJ hi hj)
    · by_cases hji : j<i
      · exact False.elim (same_prime_two_slots_impossible hji hr
          (by omega : i-j≤J) hJ hj hi)
      · omega
  subst j
  have hh : actualPeriod n tau q (p,i)+T ≤ actualPeriod n tau q (p,i) ∨
      actualPeriod n tau q (p,i)+T ≤ actualPeriod n tau q (p,i) :=
    of_decide_eq_true hf
  omega

def fullFibre (rows : List Row) (edge : Row → Nat → Bool) (q : Nat) :
    List Row := rows.filter (fun r => edge r q)

theorem assigned_from_full (rows : List Row) (sigma : Row → Nat)
    (edge : Row → Nat → Bool) (q : Nat)
    (h : ∀ r ∈ rows, edge r (sigma r) = true) :
    assigned rows sigma q =
      (fullFibre rows edge q).filter (fun r => decide (sigma r=q)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have ht := ih (fun s hs => h s (by simp [hs]))
    unfold assigned fullFibre at ht ⊢
    by_cases he : sigma r=q
    · have hh := h r (by simp)
      rw [he] at hh
      simp [List.filter,he,hh,ht]
    · cases hh : edge r q <;> simp [List.filter,he,hh,ht]

/-- If every element of the owner inventory really is the image of a
prime label, it is a positive selected offset in the original scan. -/
theorem actual_owner_inventory_fresh {n : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (qs bs : List Nat)
    (hp : ∀ q ∈ qs, Prime q)
    (hb : ∀ b ∈ bs, 0 < b ∧ b < n)
    (hback : ∀ b ∈ bs, ∃ q ∈ qs, tau q=b) :
    ∀ b ∈ bs, 0 < b ∧ Fresh n tau b := by
  intro b hm
  obtain ⟨q,hq,he⟩ := hback b hm
  exact ⟨(hb b hm).1,
    ((ledger_to_schedule h).owns q (hp q hq) b (hb b hm).2).mp he |>.1⟩

/-- The full legal graph suffices: all pair energies and local windows
are taken over COMPLETE fibres. A legal assignment exists by choice,
but no load or pair estimate may depend on its choice. -/
theorem complete_far_energy_bridge {n Z R T A : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rows : List Row) (edge : Row → Nat → Bool)
    (w : Row → Nat) (qs bs : List Nat) (windowCap cap energy cost : Nat → Nat)
    (hqs : qs.Nodup) (hbs : bs.Nodup)
    (hp : ∀ q ∈ qs, Prime q)
    (hb : ∀ b ∈ bs, 0 < b ∧ b < n)
    (hmem : ∀ q ∈ qs, tau q ∈ bs)
    (hback : ∀ b ∈ bs, ∃ q ∈ qs, tau q=b)
    (hcomplete : ∀ r ∈ rows, ∀ q, edge r q = true ↔ Legal n Z R tau r q)
    (hinventory : ∀ r ∈ rows, ∀ q, Legal n Z R tau r q → q ∈ qs)
    (hcover : ∀ r ∈ rows, ∃ q, Legal n Z R tau r q)
    (hcap0 : ∀ q ∈ qs, 0 < cap q)
    (hcap : ∀ q ∈ qs, tau q * cap q ≤ A*q.log2)
    (hcost : ∀ b ∈ bs, A ≤ b*cost b)
    (hnear : ∀ q ∈ qs, ∀ r ∈ fullFibre rows edge q,
      nearMass w (actualPeriod n tau q) T (fullFibre rows edge q) r ≤ windowCap q)
    (he : ∀ q ∈ qs,
      farEnergy w (actualPeriod n tau q) T (fullFibre rows edge q) ≤ cap q*energy q) :
    (rowSum w rows ≤ sumBy windowCap qs + n.log2*sumBy cost bs + sumBy energy qs)
      ∧ (∀ b ∈ bs, 0 < b ∧ Fresh n tau b) := by
  classical
  let sigma (r : Row) := if hr : r ∈ rows then Classical.choose (hcover r hr) else 0
  have hs : ∀ r ∈ rows, sigma r ∈ qs ∧ Legal n Z R tau r (sigma r) := by
    intro r hr
    have hl : Legal n Z R tau r (sigma r) := by
      simpa only [sigma,dite_eq_left hr] using Classical.choose_spec (hcover r hr)
    exact ⟨hinventory r hr _ hl, hl⟩
  have he' : ∀ r ∈ rows, edge r (sigma r) = true :=
    fun r hr => (hcomplete r hr _).mpr (hs r hr).2
  have hfilter (q : Nat) := assigned_from_full rows sigma edge q he'
  refine ⟨actual_far_energy_bridge (T := T) h rows sigma w qs bs windowCap cap energy cost
    hqs hbs hp hb hmem hs hcap0 hcap hcost ?_ ?_,
    actual_owner_inventory_fresh h qs bs hp hb hback⟩
  · intro q hq r hr
    rw [hfilter q] at hr ⊢
    exact Nat.le_trans (nearMass_filter_le w (actualPeriod n tau q) T
      (fullFibre rows edge q) (fun s => decide (sigma s=q)) r)
      (hnear q hq r (List.mem_filter.mp hr).1)
  · intro q hq
    rw [hfilter q]
    exact Nat.le_trans (farEnergy_filter_le w (actualPeriod n tau q) T
      (fullFibre rows edge q) (fun s => decide (sigma s=q))) (he q hq)

/-- Unlike the short initial prefix, the actual shifted window at n106
has two units, and the T=3 far energy vanishes. The period pair becomes
eligible at T=2. The original two-row graph is certified in the parent. -/
theorem actual106_shifted_window :
    let rs : List Row := [(13,1),(11,2)]
    let k := actualPeriod 106 CoreCorridorFalsifier.tau106 7
    rowSum (fun _ => 1) (rs.filter (fun r => decide (k r ≤ 1))) = 0 ∧
    nearMass (fun _ => 1) k 3 rs (13,1) = 2 ∧
    farEnergy (fun _ => 1) k 3 rs = 0 ∧
    farEnergy (fun _ => 1) k 2 rs = 2 := by
  have h7 := CoreCorridorFalsifier.actual_acquisitions.2.2.1
  have hk1 : actualPeriod 106 CoreCorridorFalsifier.tau106 7 (13,1) = 2 := by
    unfold actualPeriod
    rw [h7]
    decide
  have hk2 : actualPeriod 106 CoreCorridorFalsifier.tau106 7 (11,2) = 4 := by
    unfold actualPeriod
    rw [h7]
    decide
  simp [nearMass,farEnergy,farMass,far,rowSum,hk1,hk2]


/-- Integer AM-GM and a weighted Cauchy inequality, including zero
capacities, with no square roots or rational rounding in the kernel. -/
theorem square_amgm (a b : Nat) : 4*(a*b) ≤ (a+b)*(a+b) := by
  have aux (x y : Nat) : 4*(x*(x+y)) ≤ (x+(x+y))*(x+(x+y)) := by
    simp only [Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm y x]
    omega
  by_cases hab : a≤b
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hab
    rw [hd]
    exact aux a d
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show b≤a by omega)
    rw [Nat.mul_comm a b,Nat.add_comm a b,hd]
    exact aux b d

theorem amgm_from_square {a b c : Nat} (h : c*c ≤ a*b) : 2*c ≤ a+b := by
  by_cases he : 2*c≤a+b
  · exact he
  · have hlt : a+b<2*c := by omega
    have hp : 0<2*c := by omega
    have h1 := Nat.mul_le_mul_right (a+b) (Nat.le_of_lt hlt)
    have h2 := Nat.mul_lt_mul_of_pos_left hlt hp
    have h3 : (2*c)*(2*c)=4*(c*c) := by
      rw [show 4=2*2 by decide]
      ac_rfl
    have h4 := Nat.mul_le_mul_left 4 h
    have h5 := square_amgm a b
    omega

theorem weighted_cauchy (a b c : Nat → Nat) (qs : List Nat)
    (h : ∀ q ∈ qs, c q*c q ≤ a q*b q) :
    sumBy c qs*sumBy c qs ≤ sumBy a qs*sumBy b qs := by
  induction qs with
  | nil => simp [sumBy]
  | cons q qs ih =>
    have hh := h q (by simp)
    have ht := ih (fun r hr => h r (by simp [hr]))
    have hmul : (c q*sumBy c qs)*(c q*sumBy c qs) ≤
        (a q*sumBy b qs)*(b q*sumBy a qs) := by
      calc
        _ = (c q*c q)*(sumBy c qs*sumBy c qs) := by ac_rfl
        _ ≤ (a q*b q)*(sumBy a qs*sumBy b qs) := Nat.mul_le_mul hh ht
        _ = _ := by ac_rfl
    have hcross := amgm_from_square hmul
    rw [Nat.mul_comm (b q) (sumBy a qs)] at hcross
    simp only [sumBy,Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm (sumBy c qs) (c q)]
    omega

theorem assignment_partition (rows : List Row) (sigma : Row → Nat)
    (w : Row → Nat) (qs : List Nat) (hqs : qs.Nodup)
    (hcover : ∀ r ∈ rows, sigma r ∈ qs) :
    rowSum w rows = sumBy (fun q => rowSum w (assigned rows sigma q)) qs := by
  have hpart := cut_partition w sigma rows qs hqs
  unfold load at hpart
  rw [mass_filter_eq] at hpart
  have hfilter : rows.filter (fun r => decide (sigma r ∈ qs)) = rows := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact decide_eq_true (hcover r hr)
  rw [hfilter] at hpart
  have hh : (fun q => mass w (fun r => decide (sigma r=q)) rows) =
      (fun q => rowSum w (assigned rows sigma q)) := by
    funext q
    exact mass_filter_eq w _ rows
  rwa [hh] at hpart

/-- Exact squared apex for the COMPLETE original neighbourhoods.
The only supplied estimates are the near window cap and far pair charge.
An owner is counted once even when multiple labels have that owner. -/
theorem complete_far_energy_square_bridge {n Z R T A : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rows : List Row) (edge : Row → Nat → Bool)
    (w : Row → Nat) (qs bs : List Nat) (windowCap cap energy cost : Nat → Nat)
    (hqs : qs.Nodup) (hbs : bs.Nodup)
    (hp : ∀ q ∈ qs, Prime q)
    (hb : ∀ b ∈ bs, 0 < b ∧ b < n)
    (hmem : ∀ q ∈ qs, tau q ∈ bs)
    (hback : ∀ b ∈ bs, ∃ q ∈ qs, tau q=b)
    (hcomplete : ∀ r ∈ rows, ∀ q, edge r q = true ↔ Legal n Z R tau r q)
    (hinventory : ∀ r ∈ rows, ∀ q, Legal n Z R tau r q → q ∈ qs)
    (hcover : ∀ r ∈ rows, ∃ q, Legal n Z R tau r q)
    (hcap : ∀ q ∈ qs, tau q * cap q ≤ A*q.log2)
    (hcost : ∀ b ∈ bs, A ≤ b*cost b)
    (hnear : ∀ q ∈ qs, ∀ r ∈ fullFibre rows edge q,
      nearMass w (actualPeriod n tau q) T (fullFibre rows edge q) r ≤ windowCap q)
    (he : ∀ q ∈ qs,
      farEnergy w (actualPeriod n tau q) T (fullFibre rows edge q) ≤ cap q*energy q) :
    ((rowSum w rows - sumBy windowCap qs)*(rowSum w rows - sumBy windowCap qs)
      ≤ (n.log2*sumBy cost bs)*sumBy energy qs)
      ∧ (∀ b ∈ bs, 0 < b ∧ Fresh n tau b) := by
  classical
  let sigma (r : Row) := if hr : r ∈ rows then Classical.choose (hcover r hr) else 0
  have hlegal : ∀ r ∈ rows, Legal n Z R tau r (sigma r) := by
    intro r hr
    simpa only [sigma,dite_eq_left hr] using Classical.choose_spec (hcover r hr)
  have hlabel : ∀ r ∈ rows, sigma r ∈ qs :=
    fun r hr => hinventory r hr _ (hlegal r hr)
  have hedge : ∀ r ∈ rows, edge r (sigma r) = true :=
    fun r hr => (hcomplete r hr _).mpr (hlegal r hr)
  let L (q : Nat) := rowSum w (assigned rows sigma q)
  let x (q : Nat) := L q-windowCap q
  have hsq : ∀ q ∈ qs, x q*x q ≤ cap q*energy q := by
    intro q hq
    change (L q-windowCap q)*(L q-windowCap q) ≤ _
    have hf := assigned_from_full rows sigma edge q hedge
    have hlocal : ∀ r ∈ assigned rows sigma q,
      nearMass w (actualPeriod n tau q) T (assigned rows sigma q) r ≤ windowCap q := by
      intro r hr
      rw [hf] at hr ⊢
      exact Nat.le_trans (nearMass_filter_le w (actualPeriod n tau q) T
        (fullFibre rows edge q) (fun s => decide (sigma s=q)) r)
        (hnear q hq r (List.mem_filter.mp hr).1)
    have hpair := far_energy_square w (actualPeriod n tau q) T (windowCap q)
      (assigned rows sigma q) hlocal
    change (L q-windowCap q)*(L q-windowCap q) ≤ _ at hpair
    apply Nat.le_trans hpair
    rw [hf]
    exact Nat.le_trans (farEnergy_filter_le w (actualPeriod n tau q) T
      (fullFibre rows edge q) (fun s => decide (sigma s=q))) (he q hq)
  have hpart : rowSum w rows = sumBy L qs := assignment_partition rows sigma w qs hqs hlabel
  have hsum := sumBy_le L (fun q => windowCap q+x q) qs (by
    intro q _
    change L q ≤ windowCap q+(L q-windowCap q)
    omega)
  rw [sumBy_add,←hpart] at hsum
  have hx : rowSum w rows - sumBy windowCap qs ≤ sumBy x qs := by omega
  have htariff := actual_owner_label_tariff h qs bs cap cost hqs hbs hp hb hmem hcap hcost
  have hcs := weighted_cauchy cap energy x qs hsq
  refine ⟨?_,actual_owner_inventory_fresh h qs bs hp hb hback⟩
  exact Nat.le_trans (Nat.mul_le_mul hx hx)
    (Nat.le_trans hcs (Nat.mul_le_mul_right _ htariff))

/-- Both Cauchy and the square charge have sharp finite cases. -/
theorem cauchy_sharp :
    sumBy (fun _ => 2) [3,5] * sumBy (fun _ => 2) [3,5] =
      sumBy (fun _ => 1) [3,5] * sumBy (fun _ => 4) [3,5] := by decide


/-- Exact arithmetic support of a far pair: equivalence, not merely
a one-way relaxation. The same q must be a legal label of both rows. -/
theorem far_iff_actual_gap {n Z R T q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) {r s : Row}
    (hr : r.2 < n/r.1) (hs : s.2 < n/s.1)
    (har : hit n r.1 r.2 < n) (has : hit n s.1 s.2 < n)
    (hlr : Legal n Z R tau r q) (hls : Legal n Z R tau s q) :
    far (actualPeriod n tau q) T r s = true ↔
    (hit n r.1 r.2 + T*q ≤ hit n s.1 s.2 ∨
     hit n s.1 s.2 + T*q ≤ hit n r.1 r.2) := by
  constructor
  · exact far_actual_gap h hr hs har has hlr hls
  · intro hf
    have h1 := (actual_period_exact h hr har hlr).2
    have h2 := (actual_period_exact h hs has hls).2
    have hq : 0<q := by have := hlr.1.1; omega
    apply decide_eq_true
    rcases hf with hf|hf
    · left
      have hm : (actualPeriod n tau q r + T)*q ≤ actualPeriod n tau q s*q := by
        rw [Nat.add_mul]
        omega
      exact Nat.le_of_mul_le_mul_right hm hq
    · right
      have hm : (actualPeriod n tau q s + T)*q ≤ actualPeriod n tau q r*q := by
        rw [Nat.add_mul]
        omega
      exact Nat.le_of_mul_le_mul_right hm hq


#print axioms rowSum_le
#print axioms rowSum_mul_right
#print axioms near_far_split
#print axioms far_energy_lower
#print axioms far_energy_square
#print axioms far_energy_tariff
#print axioms sumBy_le
#print axioms sumBy_add
#print axioms sumBy_mul_left
#print axioms mapped_mass
#print axioms owner_fibre_partition
#print axioms actual_owner_label_tariff
#print axioms actual_period_exact
#print axioms far_actual_gap
#print axioms mass_filter_eq
#print axioms actual_far_energy_bridge
#print axioms shifted_window_falsifier
#print axioms rowSum_filter_le
#print axioms inner_filter_le
#print axioms nearMass_filter_le
#print axioms farEnergy_filter_le
#print axioms far_distinct_targets
#print axioms assigned_from_full
#print axioms actual_owner_inventory_fresh
#print axioms complete_far_energy_bridge
#print axioms actual106_shifted_window
#print axioms square_amgm
#print axioms amgm_from_square
#print axioms weighted_cauchy
#print axioms assignment_partition
#print axioms complete_far_energy_square_bridge
#print axioms cauchy_sharp
#print axioms far_iff_actual_gap

end Erdos460.FarPeriodEnergy
