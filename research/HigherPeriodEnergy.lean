import FarPeriodEnergy

/-! Higher separated moments at one actual endpoint. All finite
weights and resource tariffs are scaled natural numbers. -/
namespace Erdos460.HigherPeriodEnergy
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts
open Erdos460.PrimeReuseCore Erdos460.FarPeriodEnergy
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Ordered tuples of mutually separated periods, weighted by the
product of their row weights. The next row must lie in every prior
far-neighborhood because each recursive step filters the current list. -/
def tupleEnergy (w : Row → Nat) (period : Row → Nat) (T : Nat) :
    Nat → List Row → Nat
  | 0, _ => 1
  | k+1, rs => rowSum (fun r =>
      w r * tupleEnergy w period T k (rs.filter (far period T r))) rs

theorem tupleEnergy_one (w : Row → Nat) (period : Row → Nat) (T : Nat)
    (rs : List Row) : tupleEnergy w period T 1 rs = rowSum w rs := by
  simp only [tupleEnergy,Nat.mul_one]

theorem tupleEnergy_two (w : Row → Nat) (period : Row → Nat) (T : Nat)
    (rs : List Row) : tupleEnergy w period T 2 rs = farEnergy w period T rs := by
  unfold farEnergy farMass
  simp only [tupleEnergy, Nat.mul_one]

theorem rowSum_sublist_le (w : Row → Nat) {xs ys : List Row}
    (h : xs.Sublist ys) : rowSum w xs ≤ rowSum w ys := by
  induction h with
  | slnil => simp [rowSum]
  | cons _ _ ih => simp only [rowSum]; omega
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

theorem sublist_mem' {xs ys : List Row} (h : xs.Sublist ys)
    {r : Row} (hr : r ∈ xs) : r ∈ ys := h.subset hr

theorem tupleEnergy_sublist_le (w : Row → Nat) (period : Row → Nat) (T k : Nat)
    {xs ys : List Row} (h : xs.Sublist ys) :
    tupleEnergy w period T k xs ≤ tupleEnergy w period T k ys := by
  induction k generalizing xs ys with
  | zero => simp [tupleEnergy]
  | succ k ih =>
    simp only [tupleEnergy]
    calc
      rowSum (fun r => w r * tupleEnergy w period T k (xs.filter (far period T r))) xs
        ≤ rowSum (fun r => w r * tupleEnergy w period T k (ys.filter (far period T r))) xs :=
          rowSum_le _ _ _ (fun r _ => Nat.mul_le_mul_left _ (ih (h.filter _)))
      _ ≤ _ := rowSum_sublist_le _ h

theorem tupleEnergy_filter_le (w : Row → Nat) (period : Row → Nat) (T k : Nat)
    (rs : List Row) (f : Row → Bool) :
    tupleEnergy w period T k (rs.filter f) ≤ tupleEnergy w period T k rs :=
  tupleEnergy_sublist_le w period T k List.filter_sublist

/-- Removing all rows within one near-window costs at most M, even
after previous selections. The loss is (k-1) windows, not k windows. -/
theorem tupleEnergy_lower (w : Row → Nat) (period : Row → Nat) (T M : Nat)
    (k : Nat) (rs : List Row) (l : Nat)
    (hnear : ∀ r ∈ rs, nearMass w period T rs r ≤ M)
    (hsize : l + (k-1)*M ≤ rowSum w rs) :
    l^k ≤ tupleEnergy w period T k rs := by
  induction k generalizing rs with
  | zero => simp [tupleEnergy]
  | succ k ih =>
    cases k with
    | zero =>
      rw [tupleEnergy_one]
      simpa using hsize
    | succ k =>
      have hlocal : ∀ r ∈ rs, l+k*M ≤ rowSum w (rs.filter (far period T r)) := by
        intro r hr
        have hs := near_far_split w period T rs r
        have hn := hnear r hr
        change rowSum w rs = rowSum w (rs.filter (far period T r)) +
          nearMass w period T rs r at hs
        rw [show (k+1+1-1) = k+1 by omega, Nat.succ_mul] at hsize
        omega
      have hh : ∀ r ∈ rs, l^(k+1) ≤
          tupleEnergy w period T (k+1) (rs.filter (far period T r)) := by
        intro r hr
        apply ih
        · intro s hs
          exact Nat.le_trans (nearMass_filter_le w period T rs (far period T r) s)
            (hnear s (List.mem_filter.mp hs).1)
        · simpa using hlocal r hr
      have hL : l ≤ rowSum w rs := by omega
      calc
        l^(k+1+1) = l*l^(k+1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ rowSum w rs*l^(k+1) := Nat.mul_le_mul_right _ hL
        _ = rowSum (fun r => w r*l^(k+1)) rs := (rowSum_mul_right _ _ _).symm
        _ ≤ tupleEnergy w period T (k+1+1) rs :=
          rowSum_le _ _ _ (fun r hr => Nat.mul_le_mul_left _ (hh r hr))

theorem tupleEnergy_power (w : Row → Nat) (period : Row → Nat) (T M k : Nat)
    (rs : List Row) (hnear : ∀ r ∈ rs, nearMass w period T rs r ≤ M) :
    (rowSum w rs - (k-1)*M)^k ≤ tupleEnergy w period T k rs := by
  by_cases hs : (k-1)*M ≤ rowSum w rs
  · exact tupleEnergy_lower w period T M k rs _ hnear (by omega)
  · cases k with
    | zero => simp [tupleEnergy]
    | succ k =>
      rw [show rowSum w rs-(k+1-1)*M=0 by omega]
      simp

theorem rowSum_pos_witness (w : Row → Nat) (rs : List Row)
    (h : 0 < rowSum w rs) : ∃ r ∈ rs, 0 < w r := by
  induction rs with
  | nil => simp [rowSum] at h
  | cons r rs ih =>
    by_cases hw : 0<w r
    · exact ⟨r,by simp,hw⟩
    · have htail : 0<rowSum w rs := by simp only [rowSum] at h; omega
      obtain ⟨s,hs,hsw⟩ := ih htail
      exact ⟨s,by simp [hs],hsw⟩

theorem tupleEnergy_pos_pack (w : Row → Nat) (period : Row → Nat) (T k : Nat)
    (rs : List Row) (h : 0 < tupleEnergy w period T k rs) :
    ∃ xs : List Row, xs.length=k ∧
      (∀ r ∈ xs, r ∈ rs ∧ 0<w r) ∧
      xs.Pairwise (fun r s => far period T r s = true) := by
  induction k generalizing rs with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ k ih =>
    change 0<rowSum (fun r => w r*tupleEnergy w period T k
      (rs.filter (far period T r))) rs at h
    obtain ⟨r,hr,hprod⟩ := rowSum_pos_witness _ _ h
    have hpos : 0<w r ∧ 0<tupleEnergy w period T k (rs.filter (far period T r)) := by
      constructor
      · by_cases hz : w r=0
        · simp [hz] at hprod
        · omega
      · by_cases hz : tupleEnergy w period T k (rs.filter (far period T r))=0
        · simp [hz] at hprod
        · omega
    obtain ⟨xs,hlen,hmem,hsep⟩ := ih _ hpos.2
    refine ⟨r::xs,by simp [hlen],?_,?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with he|he
      · subst s; exact ⟨hr,hpos.1⟩
      · exact ⟨(List.mem_filter.mp (hmem s he).1).1,(hmem s he).2⟩
    · exact List.pairwise_cons.mpr ⟨fun s hs =>
        (List.mem_filter.mp (hmem s hs).1).2,hsep⟩

theorem pack_of_excess (w : Row → Nat) (period : Row → Nat) (T M k : Nat)
    (rs : List Row) (hnear : ∀ r ∈ rs, nearMass w period T rs r ≤ M)
    (hsize : (k-1)*M < rowSum w rs) :
    ∃ xs : List Row, xs.length=k ∧
      (∀ r ∈ xs, r ∈ rs ∧ 0<w r) ∧
      xs.Pairwise (fun r s => far period T r s = true) := by
  apply tupleEnergy_pos_pack w period T k rs
  have hh := tupleEnergy_power w period T M k rs hnear
  exact Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hh

/-- Every pair in a separated tuple for one actual legal label lies
on distinct target primes and has actual hit separation at least T*q. -/
theorem legal_pack_distinct_targets {n Z R T J q : Nat} {tau : Nat → Nat}
    (hT : 0<T) (hJ : J<q) (xs : List Row)
    (hrows : ∀ r ∈ xs, r.2<J ∧ r.2<n/r.1 ∧ Legal n Z R tau r q)
    (hsep : xs.Pairwise (fun r s => far (actualPeriod n tau q) T r s = true)) :
    (xs.map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ hsep
  intro r s hr hs hf
  exact far_distinct_targets hJ hT (hrows r hr).1 (hrows s hs).1
    (hrows r hr).2.1 (hrows s hs).2.1 (hrows r hr).2.2 (hrows s hs).2.2 hf


/-- Two ordered sequences have a nonnegative cross-difference. -/
theorem ordered_cross {a b c d : Nat} (hab : a≤b) (hcd : c≤d) :
    a*d+b*c ≤ a*c+b*d := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hcd
  rw [hu,hv]
  simp only [Nat.mul_add,Nat.add_mul]
  omega

theorem power_cross (x y k : Nat) :
    x*y^k + x^k*y ≤ x*x^k + y*y^k := by
  by_cases h : x≤y
  · have hh := ordered_cross h (Nat.pow_le_pow_left h k)
    simpa only [Nat.mul_comm y (x^k)] using hh
  · have hy : y≤x := by omega
    have hh := ordered_cross hy (Nat.pow_le_pow_left hy k)
    rw [Nat.mul_comm y (x^k)] at hh
    omega

theorem sumBy_congr' (f g : Nat → Nat) (qs : List Nat)
    (h : ∀ q ∈ qs, f q=g q) : sumBy f qs=sumBy g qs :=
  Nat.le_antisymm (sumBy_le f g qs (fun q hq => Nat.le_of_eq (h q hq)))
    (sumBy_le g f qs (fun q hq => Nat.le_of_eq (h q hq).symm))

/-- Weighted Chebyshev for powers; all operations are Nat. -/
theorem weighted_chebyshev (a v : Nat → Nat) (qs : List Nat) (k : Nat) :
    sumBy (fun q => a q*v q) qs * sumBy (fun q => a q*v q^k) qs ≤
      sumBy a qs * sumBy (fun q => a q*(v q*v q^k)) qs := by
  induction qs with
  | nil => simp [sumBy]
  | cons q qs ih =>
    let A := sumBy a qs
    let B := sumBy (fun r => a r*v r) qs
    let C := sumBy (fun r => a r*v r^k) qs
    let D := sumBy (fun r => a r*(v r*v r^k)) qs
    have hcross : v q*C + v q^k*B ≤ (v q*v q^k)*A+D := by
      have hh := sumBy_le
        (fun r => a r*(v q*v r^k + v q^k*v r))
        (fun r => a r*(v q*v q^k + v r*v r^k)) qs
        (fun r _ => Nat.mul_le_mul_left _ (power_cross (v q) (v r) k))
      calc
        v q*C+v q^k*B = sumBy
            (fun r => a r*(v q*v r^k+v q^k*v r)) qs := by
          unfold C B
          rw [←sumBy_mul_left,←sumBy_mul_left,←sumBy_add]
          apply sumBy_congr'
          intro r _
          rw [Nat.mul_add]
          congr 1 <;> ac_rfl
        _ ≤ _ := hh
        _ = (v q*v q^k)*A+D := by
          unfold A D
          rw [←sumBy_mul_left,←sumBy_add]
          apply sumBy_congr'
          intro r _
          rw [Nat.mul_add]
          congr 1 <;> ac_rfl
    have hm := Nat.mul_le_mul_left (a q) hcross
    change B*C ≤ A*D at ih
    change (a q*v q+B)*(a q*v q^k+C) ≤ (a q+A)*(a q*(v q*v q^k)+D)
    simp only [Nat.mul_add,Nat.add_mul] at hm ⊢
    rw [show a q*v q*(a q*v q^k)=a q*(a q*(v q*v q^k)) by ac_rfl,
      show B*(a q*v q^k)=a q*(v q^k*B) by ac_rfl,
      show a q*v q*C=a q*(v q*C) by ac_rfl,
      show A*(a q*(v q*v q^k))=a q*(v q*v q^k*A) by ac_rfl]
    omega

/-- Discrete weighted Jensen for every positive integer exponent, not
just dyadic powers. No real-number analytic lemma is assumed. -/
theorem weighted_jensen (a v : Nat → Nat) (qs : List Nat) (k : Nat) :
    (sumBy (fun q => a q*v q) qs)^(k+1) ≤
      (sumBy a qs)^k * sumBy (fun q => a q*v q^(k+1)) qs := by
  induction k with
  | zero => simp
  | succ k ih =>
    let S := sumBy (fun q => a q*v q) qs
    let A := sumBy a qs
    let M := sumBy (fun q => a q*v q^(k+1)) qs
    let N := sumBy (fun q => a q*v q^(k+1+1)) qs
    change S^(k+1)≤A^k*M at ih
    change S^(k+1+1)≤A^(k+1)*N
    have hh : S*M≤A*N := by
      have hc := weighted_chebyshev a v qs (k+1)
      have he : (fun q => a q*(v q*v q^(k+1))) =
          (fun q => a q*v q^(k+1+1)) := by
        funext q
        rw [show v q * v q^(k+1) = v q^(k+1+1) by exact (Nat.mul_comm _ _).trans (Nat.pow_succ _ _).symm]
      rw [he] at hc
      exact hc
    calc
      S^(k+1+1) = S^(k+1)*S := Nat.pow_succ _ _
      _ ≤ (A^k*M)*S := Nat.mul_le_mul_right _ ih
      _ = A^k*(S*M) := by ac_rfl
      _ ≤ A^k*(A*N) := Nat.mul_le_mul_left _ hh
      _ = A^(k+1)*N := by rw [Nat.pow_succ,Nat.mul_assoc]

/-- A common denominator exists in Nat for any finite list of
strictly positive capacities. This does not alter the inventory. -/
theorem positive_common_multiple (a : Nat → Nat) (qs : List Nat)
    (hp : ∀ q ∈ qs, 0<a q) :
    ∃ B : Nat, 0<B ∧ ∀ q ∈ qs, a q ∣ B := by
  induction qs with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons q qs ih =>
    obtain ⟨B,hB,hdiv⟩ := ih (fun r hr => hp r (by simp [hr]))
    refine ⟨a q*B,Nat.mul_pos (hp q (by simp)) hB,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with he|he
    · subst r; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (hdiv r he) (by rw [Nat.mul_comm]; exact Nat.dvd_mul_right _ _)

/-- Exact finite Hölder transfer, clearing denominators internally.
The supplied pointwise power bounds are the ONLY hypotheses beyond
positive capacities. -/
theorem weighted_holder (a x e : Nat → Nat) (qs : List Nat) (k : Nat)
    (hp : ∀ q ∈ qs, 0<a q)
    (h : ∀ q ∈ qs, x q^(k+1)≤a q^k*e q) :
    (sumBy x qs)^(k+1)≤(sumBy a qs)^k*sumBy e qs := by
  obtain ⟨B,hB,hdiv⟩ := positive_common_multiple a qs hp
  let v (q : Nat) := x q*(B/a q)
  have hv : ∀ q ∈ qs, a q*v q=B*x q := by
    intro q hq
    unfold v
    calc
      a q*(x q*(B/a q)) = (B/a q*a q)*x q := by ac_rfl
      _ = B*x q := by rw [Nat.div_mul_cancel (hdiv q hq)]
  have hS : sumBy (fun q => a q*v q) qs = B*sumBy x qs := by
    rw [←sumBy_mul_left]
    exact sumBy_congr' _ _ _ hv
  have hpoint : ∀ q ∈ qs, a q*v q^(k+1)≤B^(k+1)*e q := by
    intro q hq
    have he : (a q*v q)^(k+1)=(B*x q)^(k+1) := by rw [hv q hq]
    simp only [Nat.mul_pow,Nat.pow_succ (a q) k] at he
    have hm := Nat.mul_le_mul_left (B^(k+1)) (h q hq)
    have hcancel : a q^k*(a q*v q^(k+1))≤a q^k*(B^(k+1)*e q) := by
      calc
        _ = (a q^k*a q)*v q^(k+1) := by ac_rfl
        _ = B^(k+1)*x q^(k+1) := he
        _ ≤ B^(k+1)*(a q^k*e q) := hm
        _ = _ := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hcancel (Nat.pow_pos (hp q hq))
  have hm := sumBy_le (fun q => a q*v q^(k+1))
    (fun q => B^(k+1)*e q) qs hpoint
  rw [sumBy_mul_left] at hm
  have hj := weighted_jensen a v qs k
  rw [hS,Nat.mul_pow] at hj
  have hh := Nat.le_trans hj (Nat.mul_le_mul_left ((sumBy a qs)^k) hm)
  have he : (sumBy a qs)^k*(B^(k+1)*sumBy e qs)=
      B^(k+1)*((sumBy a qs)^k*sumBy e qs) := by ac_rfl
  rw [he] at hh
  exact Nat.le_of_mul_le_mul_left hh (Nat.pow_pos hB)


/-- Pairwise separation is an injectivity statement on period bins.
The argument works even when periods are not supplied in sorted order. -/
theorem far_period_bin_ne {period : Row → Nat} {T : Nat} {r s : Row}
    (hT : 0<T) (hf : far period T r s=true) :
    period r/T ≠ period s/T := by
  intro he
  have hr := Nat.mod_add_div (period r) T
  have hs := Nat.mod_add_div (period s) T
  rw [he] at hr
  have hrm := Nat.mod_lt (period r) hT
  have hsm := Nat.mod_lt (period s) hT
  have hh : period r+T≤period s ∨ period s+T≤period r := of_decide_eq_true hf
  omega

theorem period_pack_card (period : Row → Nat) (T H : Nat) (xs : List Row)
    (hT : 0<T) (hbound : ∀ r ∈ xs, period r≤H)
    (hsep : xs.Pairwise (fun r s => far period T r s=true)) :
    xs.length ≤ H/T+1 := by
  let bins := xs.map (fun r => period r/T)
  have hnd : bins.Nodup := by
    unfold bins
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact hsep.imp (fun hf => far_period_bin_ne hT hf)
  have hsub : bins ⊆ List.range (H/T+1) := by
    intro i hi
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hi
    rw [←he,List.mem_range]
    have hh := Nat.div_le_div_right (c:=T) (hbound r hr)
    omega
  have hh := List.Nodup.length_le_of_subset hnd hsub
  simpa [bins] using hh

/-- The exact actual acquisition interval gives a further finite
necessary packing constraint, with no off-by-one owner self-hit. -/
theorem actual_pack_span {n Z R T H q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hT : 0<T) (howner : tau q≤H) (xs : List Row)
    (hrows : ∀ r ∈ xs, r.2<n/r.1 ∧ hit n r.1 r.2<n ∧
      hit n r.1 r.2≤H ∧ Legal n Z R tau r q)
    (hsep : xs.Pairwise (fun r s => far (actualPeriod n tau q) T r s=true)) :
    tau q+(xs.length-1)*T*q≤H := by
  have hbound : ∀ r ∈ xs, actualPeriod n tau q r ≤ (H-tau q)/q := by
    intro r hr
    obtain ⟨hj,ha,hH,hl⟩ := hrows r hr
    have hq : 0<q := by have := hl.1.1; omega
    have he := (actual_period_exact h hj ha hl).2
    apply (Nat.le_div_iff_mul_le hq).mpr
    omega
  have hc := period_pack_card (actualPeriod n tau q) T ((H-tau q)/q) xs hT hbound hsep
  have h1 : xs.length-1≤((H-tau q)/q)/T := by
    simpa using Nat.sub_le_sub_right hc 1
  have h2 := Nat.le_trans (Nat.mul_le_mul_right T h1) (Nat.div_mul_le_self ((H-tau q)/q) T)
  have h3 := Nat.le_trans (Nat.mul_le_mul_right q h2) (Nat.div_mul_le_self (H-tau q) q)
  omega

/-- Pure complete-graph Hölder apex on arbitrary finite keys.
The exact inventory and all incidences are retained; any assignment
used in the proof is selected from the full graph. -/
theorem complete_tuple_moment
    (rows : List Row) (keys : List Nat) (edge : Row → Nat → Bool)
    (w : Row → Nat) (period : Nat → Row → Nat) (T k : Nat)
    (windowCap cap energy : Nat → Nat)
    (hkeys : keys.Nodup)
    (hcover : ∀ r ∈ rows, ∃ i ∈ keys, edge r i=true)
    (hcap : ∀ i ∈ keys, 0<cap i)
    (hnear : ∀ i ∈ keys, ∀ r ∈ fullFibre rows edge i,
      nearMass w (period i) T (fullFibre rows edge i) r ≤ windowCap i)
    (he : ∀ i ∈ keys,
      tupleEnergy w (period i) T (k+1) (fullFibre rows edge i) ≤ cap i^k*energy i) :
    (rowSum w rows-k*sumBy windowCap keys)^(k+1) ≤
      (sumBy cap keys)^k*sumBy energy keys := by
  classical
  let sigma (r : Row) := if hr : r ∈ rows then Classical.choose (hcover r hr) else 0
  have hs : ∀ r ∈ rows, sigma r ∈ keys ∧ edge r (sigma r)=true := by
    intro r hr
    simpa only [sigma,dite_eq_left hr] using Classical.choose_spec (hcover r hr)
  have hf (i : Nat) := assigned_from_full rows sigma edge i (fun r hr => (hs r hr).2)
  let L (i : Nat) := rowSum w (assigned rows sigma i)
  let x (i : Nat) := L i-k*windowCap i
  have hpoint : ∀ i ∈ keys, x i^(k+1)≤cap i^k*energy i := by
    intro i hi
    have hlocal : ∀ r ∈ assigned rows sigma i,
        nearMass w (period i) T (assigned rows sigma i) r≤windowCap i := by
      intro r hr
      rw [hf i] at hr ⊢
      exact Nat.le_trans (nearMass_filter_le w (period i) T
        (fullFibre rows edge i) (fun s => decide (sigma s=i)) r)
        (hnear i hi r (List.mem_filter.mp hr).1)
    have hpow := tupleEnergy_power w (period i) T (windowCap i) (k+1)
      (assigned rows sigma i) hlocal
    rw [show k+1-1=k by omega] at hpow
    change x i^(k+1)≤_ at hpow
    apply Nat.le_trans hpow
    rw [hf i]
    exact Nat.le_trans (tupleEnergy_filter_le w (period i) T (k+1)
      (fullFibre rows edge i) (fun s => decide (sigma s=i))) (he i hi)
  have hpart : rowSum w rows = sumBy L keys :=
    assignment_partition rows sigma w keys hkeys (fun r hr => (hs r hr).1)
  have hsum := sumBy_le L (fun i => k*windowCap i+x i) keys (by
    intro i _
    change L i≤k*windowCap i+(L i-k*windowCap i)
    omega)
  rw [sumBy_add,sumBy_mul_left,←hpart] at hsum
  have hx : rowSum w rows-k*sumBy windowCap keys≤sumBy x keys := by omega
  exact Nat.le_trans (Nat.pow_le_pow_left hx (k+1))
    (weighted_holder cap x energy keys k hcap hpoint)

/-- Arbitrary key refinement (e.g. prime/target-block) must split the
ONE label resource. In particular the same owner is not copied across
blocks. The exact global inventory is unchanged. -/
theorem split_key_tariff {n A : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (keys qs bs : List Nat) (label cap labelCap cost : Nat → Nat)
    (hqs : qs.Nodup) (hbs : bs.Nodup)
    (hp : ∀ q ∈ qs, Prime q)
    (hb : ∀ b ∈ bs, 0<b ∧ b<n)
    (hmem : ∀ q ∈ qs, tau q∈bs)
    (hkey : ∀ i ∈ keys, label i∈qs)
    (hsplit : ∀ q ∈ qs,
      sumBy cap (keys.filter (fun i => decide (label i=q)))≤labelCap q)
    (hcap : ∀ q ∈ qs, tau q*labelCap q≤A*q.log2)
    (hcost : ∀ b ∈ bs, A≤b*cost b) :
    sumBy cap keys≤n.log2*sumBy cost bs := by
  rw [owner_fibre_partition keys qs label cap hqs hkey]
  exact Nat.le_trans (sumBy_le _ _ _ hsplit)
    (actual_owner_label_tariff h qs bs labelCap cost hqs hbs hp hb hmem hcap hcost)

/-- The actual complete Legal graph may be refined by any deterministic
row bucket. Every legal edge has its corresponding key; every key edge
has the original legal label and the correct bucket. This excludes a
relaxed subgraph or duplicated owner capacity. -/
theorem actual_bucket_tuple_bridge {n Z R A : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rows : List Row) (keys qs bs : List Nat)
    (edge : Row → Nat → Bool) (label block : Nat → Nat) (bucket : Row → Nat)
    (w : Row → Nat) (T k : Nat) (windowCap cap labelCap energy cost : Nat → Nat)
    (hkeys : keys.Nodup) (hqs : qs.Nodup) (hbs : bs.Nodup)
    (hp : ∀ q ∈ qs, Prime q)
    (hb : ∀ b ∈ bs, 0<b ∧ b<n)
    (hmem : ∀ q ∈ qs, tau q∈bs)
    (hback : ∀ b ∈ bs, ∃ q ∈ qs, tau q=b)
    (hkey : ∀ i ∈ keys, label i∈qs)
    (hedge : ∀ r ∈ rows, ∀ i ∈ keys, edge r i=true ↔
      Legal n Z R tau r (label i) ∧ bucket r=block i)
    (hcomplete : ∀ r ∈ rows, ∀ q, Legal n Z R tau r q →
      ∃ i ∈ keys, label i=q ∧ block i=bucket r)
    (hcover : ∀ r ∈ rows, ∃ q, Legal n Z R tau r q)
    (hcap0 : ∀ i ∈ keys, 0<cap i)
    (hsplit : ∀ q ∈ qs,
      sumBy cap (keys.filter (fun i => decide (label i=q)))≤labelCap q)
    (hcap : ∀ q ∈ qs, tau q*labelCap q≤A*q.log2)
    (hcost : ∀ b ∈ bs, A≤b*cost b)
    (hnear : ∀ i ∈ keys, ∀ r ∈ fullFibre rows edge i,
      nearMass w (actualPeriod n tau (label i)) T (fullFibre rows edge i) r ≤ windowCap i)
    (he : ∀ i ∈ keys,
      tupleEnergy w (actualPeriod n tau (label i)) T (k+1) (fullFibre rows edge i) ≤ cap i^k*energy i) :
    (rowSum w rows-k*sumBy windowCap keys)^(k+1) ≤
      (n.log2*sumBy cost bs)^k*sumBy energy keys
      ∧ (∀ b ∈ bs, 0<b ∧ Fresh n tau b) := by
  have hc : ∀ r ∈ rows, ∃ i ∈ keys, edge r i=true := by
    intro r hr
    obtain ⟨q,hq⟩ := hcover r hr
    obtain ⟨i,hi,hl,hb'⟩ := hcomplete r hr q hq
    refine ⟨i,hi,(hedge r hr i hi).mpr ⟨?_,hb'.symm⟩⟩
    rw [hl]
    exact hq
  have hm := complete_tuple_moment rows keys edge w
    (fun i => actualPeriod n tau (label i)) T k windowCap cap energy
    hkeys hc hcap0 hnear he
  have ht := split_key_tariff h keys qs bs label cap labelCap cost
    hqs hbs hp hb hmem hkey hsplit hcap hcost
  exact ⟨Nat.le_trans hm (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht k)),
    actual_owner_inventory_fresh h qs bs hp hb hback⟩

/-- Genuine two-row core: far pairs exist, but no separated triple.
A positive pair statistic cannot be treated as a positive third moment. -/
theorem actual106_no_triple :
    let rs : List Row := [(13,1),(11,2)]
    let period := actualPeriod 106 CoreCorridorFalsifier.tau106 7
    tupleEnergy (fun _ => 1) period 2 2 rs=2 ∧
    tupleEnergy (fun _ => 1) period 2 3 rs=0 := by
  have h7 := CoreCorridorFalsifier.actual_acquisitions.2.2.1
  have hk1 : actualPeriod 106 CoreCorridorFalsifier.tau106 7 (13,1)=2 := by
    unfold actualPeriod
    rw [h7]
    decide
  have hk2 : actualPeriod 106 CoreCorridorFalsifier.tau106 7 (11,2)=4 := by
    unfold actualPeriod
    rw [h7]
    decide
  simp [tupleEnergy,far,rowSum,hk1,hk2]

theorem holder_sharp_cubic :
    (sumBy (fun _ => 2) [3,5])^3 =
      (sumBy (fun _ => 1) [3,5])^2 * sumBy (fun _ => 8) [3,5] := by decide


/-- Exact removal from a duplicate-free finite key budget. -/
theorem sumBy_remove_one (f : Nat → Nat) (keys : List Nat) (i : Nat)
    (hnd : keys.Nodup) (hi : i∈keys) :
    sumBy f keys=f i+sumBy f (keys.filter (fun j => decide (j≠i))) := by
  induction keys with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨hn,hnd'⟩ := List.nodup_cons.mp hnd
    by_cases he : j=i
    · subst j
      have hh : js.filter (fun j => !decide (j=i))=js := by
        apply List.filter_eq_self.mpr
        intro j hj
        have hne : j≠i := by intro hz; subst j; exact hn hj
        simp [hne]
      simp [sumBy,List.filter,hh]
    · have him : i∈js := by
        rcases List.mem_cons.mp hi with hz|hz
        · exact False.elim (he hz.symm)
        · exact hz
      have hh := ih hnd' him
      simp [List.filter,he,sumBy,hh]
      omega

/-- Delete full neighborhoods with small mass, until no such nonempty
fiber remains. Each key is charged only once. This is not a one-pass
degree test: the induction permits cascades of arbitrarily many rounds. -/
theorem maximal_budget_core (edge : Row → Nat → Bool) (w : Row → Nat)
    (K : Nat) (windowCap : Nat → Nat) (rows : List Row) (keys : List Nat)
    (hkeys : keys.Nodup) :
    ∃ rest : List Row, rest.Sublist rows ∧
      rowSum w rows≤rowSum w rest+K*sumBy windowCap keys ∧
      ∀ i ∈ keys, fullFibre rest edge i=[] ∨
        K*windowCap i<rowSum w (fullFibre rest edge i) := by
  classical
  have solve : ∀ m : Nat, ∀ pool : List Nat, pool.length=m → pool.Nodup →
      ∀ rs : List Row, ∃ rest : List Row, rest.Sublist rs ∧
      rowSum w rs≤rowSum w rest+K*sumBy windowCap pool ∧
      ∀ i∈pool, fullFibre rest edge i=[] ∨
        K*windowCap i<rowSum w (fullFibre rest edge i) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro pool hlen hnd rs
      by_cases hx : ∃ i∈pool, fullFibre rs edge i≠[] ∧
        rowSum w (fullFibre rs edge i)≤K*windowCap i
      · obtain ⟨i,hi,_hne,hsmall⟩ := hx
        let next := pool.filter (fun j => decide (j≠i))
        let rem := rs.filter (fun r => !edge r i)
        have hlt : next.length<m := by
          rw [←hlen]
          exact List.length_filter_lt_length_iff_exists.mpr ⟨i,hi,by simp⟩
        obtain ⟨rest,hsub,hloss,hcore⟩ := ih next.length hlt next rfl
          (List.Pairwise.filter _ hnd) rem
        have hkeys' : sumBy windowCap pool=windowCap i+sumBy windowCap next :=
          sumBy_remove_one windowCap pool i hnd hi
        have hsplit : rowSum w rs=rowSum w (fullFibre rs edge i)+rowSum w rem :=
          rowSum_split w (fun r => edge r i) rs
        refine ⟨rest,hsub.trans List.filter_sublist,?_,?_⟩
        · rw [hkeys',Nat.mul_add]
          omega
        · intro j hj
          by_cases he : j=i
          · subst j
            left
            apply List.filter_eq_nil_iff.mpr
            intro r hr
            have hm := (List.mem_filter.mp (hsub.subset hr)).2
            cases hh : edge r i <;> simp [hh] at hm ⊢
          · exact hcore j (List.mem_filter.mpr ⟨hj,decide_eq_true he⟩)
      · refine ⟨rs,List.Sublist.refl _,by omega,?_⟩
        intro i hi
        by_cases hz : fullFibre rs edge i=[]
        · exact Or.inl hz
        · right
          have hn : ¬ rowSum w (fullFibre rs edge i)≤K*windowCap i :=
            fun hh => hx ⟨i,hi,hz,hh⟩
          omega
  exact solve keys.length keys rfl hkeys rows

/-- Uniform window caps on the ORIGINAL complete graph pay all
subsequent deletions. Every remaining nonempty fiber has a separated
tuple of K+1 positive-weight rows. All original edges are unchanged. -/
theorem exists_packed_core (rows : List Row) (keys : List Nat)
    (edge : Row → Nat → Bool) (w : Row → Nat) (period : Nat → Row → Nat)
    (T K : Nat) (windowCap : Nat → Nat) (hkeys : keys.Nodup)
    (hnear : ∀ i∈keys, ∀ r∈fullFibre rows edge i,
      nearMass w (period i) T (fullFibre rows edge i) r≤windowCap i) :
    ∃ rest : List Row, rest.Sublist rows ∧
      rowSum w rows≤rowSum w rest+K*sumBy windowCap keys ∧
      ∀ i∈keys, fullFibre rest edge i=[] ∨
        ∃ xs : List Row, xs.length=K+1 ∧
          (∀ r∈xs, r∈fullFibre rest edge i ∧ 0<w r) ∧
          xs.Pairwise (fun r s => far (period i) T r s=true) := by
  obtain ⟨rest,hsub,hloss,hcore⟩ :=
    maximal_budget_core edge w K windowCap rows keys hkeys
  refine ⟨rest,hsub,hloss,?_⟩
  intro i hi
  rcases hcore i hi with hz|hm
  · exact Or.inl hz
  · right
    apply pack_of_excess w (period i) T (windowCap i) (K+1) (fullFibre rest edge i)
    · intro r hr
      have hsub' : (fullFibre rest edge i).Sublist (fullFibre rows edge i) :=
        hsub.filter _
      have hn : nearMass w (period i) T (fullFibre rest edge i) r≤
          nearMass w (period i) T (fullFibre rows edge i) r :=
        rowSum_sublist_le w (hsub'.filter _)
      exact Nat.le_trans hn (hnear i hi r (hsub'.subset hr))
    · simpa using hm

/-- Actual prime/block version of the packed-core theorem. The exact
key edges are original Legal labels in the row's actual block.
Every selected pack is made of distinct primary primes and has
the original strict chronology. -/
theorem actual_packed_core {n Z R J : Nat} {tau : Nat → Nat}
    (rows : List Row) (keys : List Nat) (edge : Row → Nat → Bool)
    (label block : Nat → Nat) (bucket : Row → Nat)
    (w : Row → Nat) (T K : Nat) (windowCap : Nat → Nat)
    (hT : 0<T) (hkeys : keys.Nodup)
    (hJ : ∀ i∈keys, J<label i)
    (hrows : ∀ r∈rows, r.2<J ∧ r.2<n/r.1)
    (hedge : ∀ r∈rows, ∀ i∈keys, edge r i=true ↔
      Legal n Z R tau r (label i) ∧ bucket r=block i)
    (hcomplete : ∀ r∈rows, ∀ q, Legal n Z R tau r q →
      ∃ i∈keys, label i=q ∧ block i=bucket r)
    (hnear : ∀ i∈keys, ∀ r∈fullFibre rows edge i,
      nearMass w (actualPeriod n tau (label i)) T (fullFibre rows edge i) r≤windowCap i) :
    ∃ rest : List Row, rest.Sublist rows ∧
      rowSum w rows≤rowSum w rest+K*sumBy windowCap keys ∧
      (∀ r∈rest, ∀ q, Legal n Z R tau r q →
        ∃ i∈keys, label i=q ∧ block i=bucket r ∧ edge r i=true) ∧
      ∀ i∈keys, fullFibre rest edge i=[] ∨
        ∃ xs : List Row, xs.length=K+1 ∧
          (∀ r∈xs, r∈fullFibre rest edge i ∧ 0<w r) ∧
          xs.Pairwise (fun r s => far (actualPeriod n tau (label i)) T r s=true) ∧
          (xs.map Prod.fst).Nodup := by
  obtain ⟨rest,hsub,hloss,hcore⟩ := exists_packed_core rows keys edge w
    (fun i => actualPeriod n tau (label i)) T K windowCap hkeys hnear
  refine ⟨rest,hsub,hloss,?_,?_⟩
  · intro r hr q hq
    have hm := hsub.subset hr
    obtain ⟨i,hi,hl,hb⟩ := hcomplete r hm q hq
    refine ⟨i,hi,hl,hb,(hedge r hm i hi).mpr ⟨?_,hb.symm⟩⟩
    rw [hl]; exact hq
  · intro i hi
    rcases hcore i hi with hz|⟨xs,hlen,hmem,hsep⟩
    · exact Or.inl hz
    · right
      refine ⟨xs,hlen,hmem,hsep,legal_pack_distinct_targets (Z := Z) (R := R) hT (hJ i hi) xs ?_ hsep⟩
      intro r hr
      have hh := List.mem_filter.mp (hmem r hr).1
      have hm := hsub.subset hh.1
      exact ⟨(hrows r hm).1,(hrows r hm).2,((hedge r hm i hi).mp hh.2).1⟩


/-- Actual positive triple fixture; unlike abstract interval packs,
this is the full greedy scan at n=126. -/
def offsets126 (a : Nat) : Prop :=
  a=0 ∨ a=1 ∨ a=5 ∨ a=13 ∨ a=17 ∨ a=19 ∨ a=23 ∨ a=25 ∨
  a=29 ∨ a=37 ∨ a=43 ∨ a=47 ∨ a=53 ∨ a=55 ∨ a=59 ∨ a=65 ∨
  a=67 ∨ a=73 ∨ a=79 ∨ a=83 ∨ a=85 ∨ a=89 ∨ a=95 ∨ a=97 ∨
  a=103 ∨ a=107 ∨ a=109 ∨ a=113 ∨ a=125

instance : DecidablePred offsets126 := fun a => by unfold offsets126; infer_instance

set_option maxRecDepth 100000 in
theorem greedy126 : Greedy 126 offsets126 := by
  apply Erdos460.SupportDeadlines.greedy_of_finite_check
  · intro d hd hs
    simp only [offsets126] at hs
    omega
  · decide

noncomputable def tau126 : Nat → Nat := owner 126 offsets126

private theorem prime5' : Prime 5 :=
  Erdos460.SupportDeadlines.prime_of_finite_check (by decide) (by decide)
private theorem prime17' : Prime 17 :=
  Erdos460.SupportDeadlines.prime_of_finite_check (by decide) (by decide)
private theorem prime19' : Prime 19 :=
  Erdos460.SupportDeadlines.prime_of_finite_check (by decide) (by decide)
private theorem prime23' : Prime 23 :=
  Erdos460.SupportDeadlines.prime_of_finite_check (by decide) (by decide)

theorem actual126_acquisitions :
    tau126 5=1 ∧ tau126 17=109 ∧ tau126 19=107 ∧ tau126 23=103 := by
  exact ⟨(owner_spec greedy126 prime5' (by decide : 1<126)).mpr ⟨by decide,by decide⟩,
    (owner_spec greedy126 prime17' (by decide : 109<126)).mpr ⟨by decide,by decide⟩,
    (owner_spec greedy126 prime19' (by decide : 107<126)).mpr ⟨by decide,by decide⟩,
    (owner_spec greedy126 prime23' (by decide : 103<126)).mpr ⟨by decide,by decide⟩⟩

def triple126 : List Row := [(17,2),(19,1),(23,0)]

/-- Every row of the triple has sole legal blocker 5; each target is
still delayed, and all three lie in the SAME dyadic target block. -/
theorem actual126_triple_legal :
    ∀ r∈triple126, r.2<4 ∧ r.2<126/r.1 ∧
      hit 126 r.1 r.2<tau126 r.1 ∧ r.1.log2=4 ∧
      (∀ q, Legal 126 1 1 tau126 r q ↔ q=5) := by
  obtain ⟨h5,h17,h19,h23⟩ := actual126_acquisitions
  intro r hr
  have hh : r=(17,2) ∨ r=(19,1) ∨ r=(23,0) := by simpa [triple126] using hr
  have proveLabel (s : Row) (hc : cofactor 126 s.1 s.2=5)
      (hp : 5<s.1) (hhit : 1<hit 126 s.1 s.2) (q : Nat) :
      Legal 126 1 1 tau126 s q ↔ q=5 := by
    constructor
    · intro hl
      obtain ⟨hq,_hne,hdiv,_⟩ := hl
      rw [hc] at hdiv
      exact (prime5'.2 q hdiv).resolve_left (by have := hq.1; omega)
    · intro he
      subst q
      refine ⟨prime5',by omega,by rw [hc]; exact Nat.dvd_refl 5,by decide,by omega,by omega,by omega⟩
  rcases hh with rfl|rfl|rfl
  · refine ⟨by decide,by decide,?_,by decide,proveLabel _ (by decide) (by decide) (by decide)⟩
    rw [h17]; decide
  · refine ⟨by decide,by decide,?_,by decide,proveLabel _ (by decide) (by decide) (by decide)⟩
    rw [h19]; decide
  · refine ⟨by decide,by decide,?_,by decide,proveLabel _ (by decide) (by decide) (by decide)⟩
    rw [h23]; decide

theorem actual126_triple_energy :
    tupleEnergy (fun _ => 1) (actualPeriod 126 tau126 5) 2 3 triple126=6 ∧
      tupleEnergy (fun _ => 1) (actualPeriod 126 tau126 5) 3 3 triple126=0 := by
  have h5 := actual126_acquisitions.1
  have h1 : actualPeriod 126 tau126 5 (17,2)=8 := by unfold actualPeriod; rw [h5]; decide
  have h2 : actualPeriod 126 tau126 5 (19,1)=6 := by unfold actualPeriod; rw [h5]; decide
  have h3 : actualPeriod 126 tau126 5 (23,0)=2 := by unfold actualPeriod; rw [h5]; decide
  simp [triple126,tupleEnergy,far,rowSum,h1,h2,h3]

#print axioms tupleEnergy_one
#print axioms tupleEnergy_two
#print axioms rowSum_sublist_le
#print axioms sublist_mem'
#print axioms tupleEnergy_sublist_le
#print axioms tupleEnergy_filter_le
#print axioms tupleEnergy_lower
#print axioms tupleEnergy_power
#print axioms rowSum_pos_witness
#print axioms tupleEnergy_pos_pack
#print axioms pack_of_excess
#print axioms legal_pack_distinct_targets
#print axioms ordered_cross
#print axioms power_cross
#print axioms sumBy_congr'
#print axioms weighted_chebyshev
#print axioms weighted_jensen
#print axioms positive_common_multiple
#print axioms weighted_holder
#print axioms far_period_bin_ne
#print axioms period_pack_card
#print axioms actual_pack_span
#print axioms complete_tuple_moment
#print axioms split_key_tariff
#print axioms actual_bucket_tuple_bridge
#print axioms actual106_no_triple
#print axioms holder_sharp_cubic
#print axioms sumBy_remove_one
#print axioms maximal_budget_core
#print axioms exists_packed_core
#print axioms actual_packed_core
#print axioms greedy126
#print axioms actual126_acquisitions
#print axioms actual126_triple_legal
#print axioms actual126_triple_energy

end Erdos460.HigherPeriodEnergy
