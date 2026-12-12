import HigherPeriodEnergy
import NearPeriodBudget

/-! Exact shifted-wheel retirement at actual legal incidences.
The counting and weighted divisor grouping use only core Lean. -/
namespace Erdos460.AdaptiveWheel
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts
open Erdos460.PrimeTicket Erdos460.PrimeReuseCore Erdos460.NearPeriodBudget
open Erdos460.FarPeriodEnergy Erdos460.HigherPeriodEnergy
set_option autoImplicit false
set_option maxHeartbeats 0

def residues (M : Nat) : List Nat :=
  (List.range M).filter (fun r => decide (Nat.Coprime r M))

def phi (M : Nat) : Nat := (residues M).length

def pool (m c T M : Nat) : List Nat :=
  (List.range m).filter (fun k =>
    decide (c<k+T ∧ k<c+T ∧ Nat.Coprime (m-k) M))

theorem pool_mem {m c T M k : Nat} :
    k∈pool m c T M ↔ k<m ∧ c<k+T ∧ k<c+T ∧ Nat.Coprime (m-k) M := by
  simp [pool]

theorem pool_nodup (m c T M : Nat) : (pool m c T M).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem quotient_window {a u L M : Nat} (hM : 0<M)
    (ha : a≤u) (hu : u≤a+L) :
    u/M-a/M < L/M+2 := by
  have h := Nat.div_le_div_right (c:=M) hu
  rw [Nat.add_div hM] at h
  have h0 := Nat.div_le_div_right (c:=M) ha
  apply Nat.sub_lt_left_of_lt_add
  · exact h0
  · split at h <;> omega

theorem residue_coprime {u M : Nat} (h : Nat.Coprime u M) :
    Nat.Coprime (u%M) M := by
  unfold Nat.Coprime at h ⊢
  rw [← Nat.gcd_rec M u, Nat.gcd_comm]
  exact h

def grid (C M : Nat) : List (Nat × Nat) :=
  (List.range C).flatMap (fun i => (residues M).map (fun r => (i,r)))

theorem grid_length (C M : Nat) : (grid C M).length=C*phi M := by
  unfold grid
  have aux (xs : List Nat) :
      (xs.flatMap (fun i => (residues M).map (fun r => (i,r)))).length =
        xs.length*phi M := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,ih,
        List.length_cons,Nat.succ_mul]
      unfold phi
      omega
  rw [aux,List.length_range]

theorem pool_card (m c T M : Nat) (hM : 0<M) :
    (pool m c T M).length ≤ (2*T/M+2)*phi M := by
  let a := m-(c+T)
  let f (k : Nat) : Nat × Nat := ((m-k)/M-a/M,(m-k)%M)
  have hb : ∀ k∈pool m c T M, a≤m-k ∧ m-k≤a+2*T := by
    intro k hk
    obtain ⟨hkm,hc,hk',_⟩ := pool_mem.mp hk
    dsimp [a]
    omega
  have hinj : ∀ k∈pool m c T M, ∀ l∈pool m c T M, f k=f l → k=l := by
    intro k hk l hl he
    have hq := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    change (m-k)/M-a/M=(m-l)/M-a/M at hq
    change (m-k)%M=(m-l)%M at hr
    have h1 := Nat.div_le_div_right (c:=M) (hb k hk).1
    have h2 := Nat.div_le_div_right (c:=M) (hb l hl).1
    have hq' : (m-k)/M=(m-l)/M := by omega
    have hk' := Nat.mod_add_div (m-k) M
    have hl' := Nat.mod_add_div (m-l) M
    rw [hq',hr] at hk'
    have hkm := (pool_mem.mp hk).1
    have hlm := (pool_mem.mp hl).1
    omega
  have hnd : ((pool m c T M).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp (pool_nodup m c T M))
    intro k l hk hl hne he
    exact hne (hinj k hk l hl he)
  have hsub : (pool m c T M).map f ⊆ grid (2*T/M+2) M := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
    unfold grid
    apply List.mem_flatMap.mpr
    refine ⟨(f k).1,?_,?_⟩
    · apply List.mem_range.mpr
      exact quotient_window hM (hb k hk).1 (hb k hk).2
    · apply List.mem_map.mpr
      refine ⟨(f k).2,?_,rfl⟩
      have hmod : (m-k)%M<M := Nat.mod_lt _ hM
      have hc := residue_coprime (pool_mem.mp hk).2.2.2
      change (m-k)%M ∈ residues M
      simp [residues,hmod]
      exact hc
  have hlen := List.Nodup.length_le_of_subset hnd hsub
  rw [List.length_map,grid_length] at hlen
  exact hlen

theorem pool_scaled_card (m c T M : Nat) (hM : 0<M) :
    M*(pool m c T M).length ≤ (2*T+2*M)*phi M := by
  calc
    M*(pool m c T M).length ≤ M*((2*T/M+2)*phi M) :=
      Nat.mul_le_mul_left _ (pool_card m c T M hM)
    _ = ((2*T/M)*M+2*M)*phi M := by
      rw [← Nat.mul_assoc,Nat.mul_add]
      congr 1 <;> ac_rfl
    _ ≤ (2*T+2*M)*phi M :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

/-- The roughness of the full translate transfers to the exact quotient
by its actual blocker. No free residue representative is introduced. -/
theorem legal_quotient {n Z R q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) {r : Row} (hj : r.2<n/r.1)
    (ha : hit n r.1 r.2<n) (hl : Legal n Z R tau r q) :
    actualPeriod n tau q r < (n-tau q)/q ∧
      n-hit n r.1 r.2 = ((n-tau q)/q-actualPeriod n tau q r)*q := by
  have hq : 0<q := by have := hl.1.1; omega
  have hb : tau q<n := by have := hl.2.2.2.2.2.1; omega
  have hm := Nat.div_mul_cancel (h.incidence q hl.1 hb)
  have hp := (actual_period_exact h hj ha hl).2
  have hlt : actualPeriod n tau q r*q < (n-tau q)/q*q := by omega
  have hk : actualPeriod n tau q r < (n-tau q)/q := by
    by_cases hh : (n-tau q)/q ≤ actualPeriod n tau q r
    · have hc := Nat.mul_le_mul_right q hh
      omega
    · omega
  refine ⟨hk,?_⟩
  rw [Nat.mul_sub_right_distrib,hm]
  omega

theorem quotient_wheel_coprime {n Z R q M : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) {r : Row} (hj : r.2<n/r.1)
    (ha : hit n r.1 r.2<n) (hl : Legal n Z R tau r q)
    (hrough : ∀ p, Prime p → p∣n-hit n r.1 r.2 → Z<p)
    (hM : ∀ p, Prime p → p∣M → p≤Z) :
    Nat.Coprime ((n-tau q)/q-actualPeriod n tau q r) M := by
  have hdata := legal_quotient h hj ha hl
  apply (coprime_iff_no_common_prime (by omega : 0<(n-tau q)/q-actualPeriod n tau q r)).mpr
  intro p hp hu hdiv
  have hmark : p∣n-hit n r.1 r.2 := by
    rw [hdata.2]
    exact Nat.dvd_trans hu (Nat.dvd_mul_right _ _)
  have h1 := hrough p hp hmark
  have h2 := hM p hp hdiv
  omega

theorem rowSum_mul_left (f : Row → Nat) (rs : List Row) (c : Nat) :
    rowSum (fun r => c*f r) rs=c*rowSum f rs := by
  induction rs with
  | nil => simp [rowSum]
  | cons r rs ih => simp only [rowSum,ih,Nat.mul_add]

theorem rowSum_map_fst (f : Nat → Nat) (rs : List Row) :
    rowSum (fun r => f r.1) rs=sumBy f (rs.map Prod.fst) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [rowSum,List.map_cons,sumBy,ih]

/-- A fixed period's full target weight is paid by a single actual
translate, with the block lower endpoint P instead of R*q. -/
theorem fixed_block_budget {n Z R D q P k : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rs : List Row) (w : Row → Nat)
    (hnd : rs.Nodup)
    (hrows : ∀ r∈rs, Prime r.1 ∧ P≤r.1 ∧ r.2<n/r.1 ∧
      hit n r.1 r.2<n ∧ Legal n Z R tau r q ∧
      actualPeriod n tau q r=k ∧ r.1*w r≤D*r.1.log2) :
    P*rowSum w rs≤D*n.log2 := by
  by_cases he : rs=[]
  · simp [he,rowSum]
  · obtain ⟨r,hr⟩ : ∃ r, r∈rs := by
      cases rs with
      | nil => contradiction
      | cons r rs => exact ⟨r,by simp⟩
    let a := tau q+k*q
    have hhit : ∀ s∈rs, hit n s.1 s.2=a := by
      intro s hs
      obtain ⟨_,_,hj,ha,hl,hk,_⟩ := hrows s hs
      have hh := (actual_period_exact h hj ha hl).2
      rwa [hk] at hh
    have ha : a<n := by rw [←hhit r hr]; exact (hrows r hr).2.2.2.1
    let ps := rs.map Prod.fst
    have hp : ∀ p∈ps, Prime p := by
      intro p hp
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
      exact (hrows s hs).1
    have hd : ∀ p∈ps, p∣n-a := by
      intro p hp
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
      exact fixed_hit_primary_dvd (hrows s hs).2.2.1 (hhit s hs)
    have hps : ps.Nodup := by
      unfold ps
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hnd)
      intro s t hs ht hne he
      rcases s with ⟨p,j⟩
      rcases t with ⟨v,l⟩
      change p=v at he
      subst v
      have hh : hit n p j=hit n p l := (hhit (p,j) hs).trans (hhit (p,l) ht).symm
      have hj := hit_slot_unique (by have := (hrows (p,j) hs).1.1; omega) hh
      subst l
      exact hne rfl
    have hfilter : ps.filter (fun p => decide (p∣n-a))=ps := by
      apply List.filter_eq_self.mpr
      intro p hp
      exact decide_eq_true (hd p hp)
    have hbits := divisor_bits ps (show 0<n-a by omega) hp hps
    rw [hfilter] at hbits
    have hlog : (n-a).log2≤n.log2 :=
      (Nat.le_log2 (by omega : n≠0)).mpr
        (Nat.le_trans (Nat.log2_self_le (by omega : n-a≠0)) (Nat.sub_le n a))
    have hpoint : ∀ s∈rs, P*w s≤D*s.1.log2 := by
      intro s hs
      exact Nat.le_trans (Nat.mul_le_mul_right _ (hrows s hs).2.1)
        (hrows s hs).2.2.2.2.2.2
    calc
      P*rowSum w rs = rowSum (fun s => P*w s) rs := (rowSum_mul_left w rs P).symm
      _ ≤ rowSum (fun s => D*s.1.log2) rs := rowSum_le _ _ _ hpoint
      _ = D*sumBy Nat.log2 ps := by rw [rowSum_mul_left,rowSum_map_fst]
      _ ≤ D*n.log2 := Nat.mul_le_mul_left _ (Nat.le_trans hbits hlog)

theorem sumBy_const (f : Nat) (xs : List Nat) :
    sumBy (fun _ => f) xs=f*xs.length := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih => simp only [sumBy,List.length_cons,ih,Nat.mul_succ]; omega

/-- Weighted window at any center, not only a center present in the
list. Exact arithmetic inequality without real-valued sieve inputs. -/
theorem actual_window_budget {n Z R q P D M c T : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rs : List Row) (w : Row → Nat)
    (hnd : rs.Nodup) (hM : 0<M)
    (hwheel : ∀ p, Prime p → p∣M → p≤Z)
    (hrows : ∀ r∈rs, Prime r.1 ∧ P≤r.1 ∧ r.2<n/r.1 ∧
      hit n r.1 r.2<n ∧ Legal n Z R tau r q ∧
      r.1*w r≤D*r.1.log2 ∧
      (∀ p, Prime p → p∣n-hit n r.1 r.2 → Z<p)) :
    M*P*rowSum w (rs.filter (fun r =>
      decide (c<actualPeriod n tau q r+T ∧ actualPeriod n tau q r<c+T))) ≤
      D*n.log2*(2*T+2*M)*phi M := by
  let per := actualPeriod n tau q
  let near := rs.filter (fun r => decide (c<per r+T ∧ per r<c+T))
  let ks := pool ((n-tau q)/q) c T M
  have hmem : ∀ r∈near, per r∈ks := by
    intro r hr
    obtain ⟨hm,hnear⟩ := List.mem_filter.mp hr
    have hn : c<per r+T ∧ per r<c+T := of_decide_eq_true hnear
    obtain ⟨hp,hpP,hj,ha,hl,hw,hrough⟩ := hrows r hm
    exact pool_mem.mpr ⟨(legal_quotient h hj ha hl).1,hn.1,hn.2,
      quotient_wheel_coprime h hj ha hl hrough hwheel⟩
  have hpart : rowSum w near=sumBy (fun k => rowSum w (assigned near per k)) ks :=
    assignment_partition near per w ks (pool_nodup _ _ _ _) hmem
  have hcap : ∀ k∈ks, P*rowSum w (assigned near per k)≤D*n.log2 := by
    intro k _
    apply fixed_block_budget h _ w
    · exact List.Pairwise.filter _ (List.Pairwise.filter _ hnd)
    · intro r hr
      obtain ⟨hm,hk⟩ := List.mem_filter.mp hr
      obtain ⟨hp,hpP,hj,ha,hl,hw,_⟩ := hrows r (List.mem_filter.mp hm).1
      exact ⟨hp,hpP,hj,ha,hl,of_decide_eq_true hk,hw⟩
  have hsum := sumBy_le (fun k => P*rowSum w (assigned near per k))
    (fun _ => D*n.log2) ks hcap
  rw [sumBy_mul_left,sumBy_const,←hpart] at hsum
  calc
    M*P*rowSum w near = M*(P*rowSum w near) := by ac_rfl
    _ ≤ M*(D*n.log2*ks.length) := Nat.mul_le_mul_left _ hsum
    _ = D*n.log2*(M*ks.length) := by ac_rfl
    _ ≤ D*n.log2*((2*T+2*M)*phi M) :=
      Nat.mul_le_mul_left _ (pool_scaled_card _ _ _ _ hM)
    _ = _ := by ac_rfl


/-- The exact maximum need not be computed. A uniform quotient-wheel
upper bound is a usable scaled-integer window cap. -/
def windowCap (n D M P T : Nat) : Nat :=
  (D*n.log2*(2*T+2*M)*phi M)/(M*P)

theorem near_filter_eq (per : Row → Nat) (T : Nat) (r : Row) :
    (fun s => !far per T r s) =
      (fun s => decide (per r<per s+T ∧ per s<per r+T)) := by
  funext s
  unfold far
  by_cases h : per r+T≤per s ∨ per s+T≤per r
  · have hn : ¬(per r<per s+T ∧ per s<per r+T) := by omega
    simp [h,hn]
  · have hp : per r<per s+T ∧ per s<per r+T := by omega
    simp [h,hp]

theorem actual_near_cap {n Z R q P D M T : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rs : List Row) (w : Row → Nat)
    (hnd : rs.Nodup) (hM : 0<M) (hP : 0<P)
    (hwheel : ∀ p, Prime p → p∣M → p≤Z)
    (hrows : ∀ r∈rs, Prime r.1 ∧ P≤r.1 ∧ r.2<n/r.1 ∧
      hit n r.1 r.2<n ∧ Legal n Z R tau r q ∧
      r.1*w r≤D*r.1.log2 ∧
      (∀ p, Prime p → p∣n-hit n r.1 r.2 → Z<p))
    (r : Row) :
    nearMass w (actualPeriod n tau q) T rs r≤windowCap n D M P T := by
  unfold nearMass windowCap
  rw [near_filter_eq]
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hM hP)).mpr
  rw [Nat.mul_comm]
  exact actual_window_budget h rs w hnd hM hwheel hrows

/-- A finite nonnegative sum over distinct indices is monotone
under inclusion; no multiplicity is silently discarded. -/
theorem sumBy_subset_le (f : Nat → Nat) (xs ys : List Nat)
    (hx : xs.Nodup) (hy : ys.Nodup) (hs : xs⊆ys) :
    sumBy f xs≤sumBy f ys := by
  induction xs generalizing ys with
  | nil => simp [sumBy]
  | cons x xs ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp hx
    have hm : x∈ys := hs (by simp)
    let tail := ys.filter (fun y => decide (y≠x))
    have htail : xs⊆tail := by
      intro y hy'
      apply List.mem_filter.mpr
      refine ⟨hs (by simp [hy']),decide_eq_true ?_⟩
      intro he
      subst y
      exact hn hy'
    have hle := ih tail hnd (List.Pairwise.filter _ hy) htail
    have hsum := sumBy_remove_one f ys x hy hm
    change sumBy f ys=f x+sumBy f tail at hsum
    rw [hsum,sumBy]
    exact Nat.add_le_add_left hle _

theorem sumBy_append (f : Nat → Nat) (xs ys : List Nat) :
    sumBy f (xs++ys)=sumBy f xs+sumBy f ys := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih => simp only [List.cons_append,sumBy,ih,Nat.add_assoc]

theorem sumBy_map' (f g : Nat → Nat) (xs : List Nat) :
    sumBy f (xs.map g)=sumBy (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,sumBy,ih]

/-- Exact finite geometric sum, including the top endpoint. -/
theorem geom_range_exact (H : Nat) :
    sumBy (fun i => 2^(H-i)) (List.range (H+1)) + 1 = 2*2^H := by
  induction H with
  | zero => decide
  | succ H ih =>
    rw [List.range_succ, sumBy_append]
    have he : ∀ i∈List.range (H+1),
        2^(H+1-i)=2*2^(H-i) := by
      intro i hi
      have hle := List.mem_range.mp hi
      rw [show H+1-i=(H-i)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    rw [sumBy_congr' _ _ _ he,sumBy_mul_left]
    simp only [sumBy,Nat.add_zero,Nat.sub_self,Nat.pow_zero,Nat.pow_succ]
    omega

theorem geom_range (H : Nat) :
    sumBy (fun i => 2^(H-i)) (List.range (H+1)) ≤ 2*2^H := by
  have h := geom_range_exact H
  omega

/-- At most h indices in any quotient bin. The actual finite index
inventory can be sparse; there is no requirement to fill every bin. -/
theorem div_fibre_card (ds : List Nat) (h k : Nat) (hh : 0<h)
    (hnd : ds.Nodup) :
    (ds.filter (fun d => decide (d/h=k))).length≤h := by
  let xs := ds.filter (fun d => decide (d/h=k))
  have hm : ∀ d∈xs, d/h=k := fun d hd => of_decide_eq_true (List.mem_filter.mp hd).2
  have hmap : (xs.map (fun d => d%h)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _
      (List.nodup_iff_pairwise_ne.mp (List.Pairwise.filter _ hnd))
    intro d e hd he hne heq
    have hd' := Nat.mod_add_div d h
    have he' := Nat.mod_add_div e h
    have hdiv : d/h=e/h := (hm d hd).trans (hm e he).symm
    rw [hdiv,heq] at hd'
    exact hne (hd'.symm.trans he')
  have hs : xs.map (fun d => d%h) ⊆ List.range h := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.mod_lt _ hh)
  have hlen := List.Nodup.length_le_of_subset hmap hs
  simpa [xs] using hlen

/-- General near-linear dyadic allocation: h controls the loss in
exponent. The proof groups d by floor(d/h) and pays each bin once. -/
theorem grouped_geom (H h : Nat) (hh : 0<h) (ds : List Nat)
    (hnd : ds.Nodup) (hbound : ∀ d∈ds, d≤H) :
    sumBy (fun d => 2^(H-d/h)) ds≤2*h*2^H := by
  let bins := List.range (H+1)
  have hmem : ∀ d∈ds, d/h∈bins := by
    intro d hd
    apply List.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.div_le_self _ _) (hbound d hd))
  rw [owner_fibre_partition ds bins (fun d => d/h) (fun d => 2^(H-d/h))
    List.nodup_range hmem]
  have hpoint : ∀ k∈bins,
      sumBy (fun d => 2^(H-d/h)) (ds.filter (fun d => decide (d/h=k)))
        ≤ h*2^(H-k) := by
    intro k _
    rw [sumBy_congr' _ (fun _ => 2^(H-k)) _ (by
      intro d hd
      have he : d/h=k := of_decide_eq_true (List.mem_filter.mp hd).2
      rw [he]),sumBy_const]
    have hc := div_fibre_card ds h k hh hnd
    calc
      _ ≤ 2^(H-k)*h := Nat.mul_le_mul_left _ hc
      _ = _ := Nat.mul_comm _ _
  calc
    _ ≤ sumBy (fun k => h*2^(H-k)) bins := sumBy_le _ _ _ hpoint
    _ = h*sumBy (fun k => 2^(H-k)) bins := sumBy_mul_left _ _ _
    _ ≤ h*(2*2^H) := Nat.mul_le_mul_left _ (geom_range H)
    _ = _ := by ac_rfl

def adaptiveWidth (R T h q B : Nat) : Nat :=
  let d := B-(R*q).log2
  T*2^(d-d/h)

theorem width_positive (R T h q B : Nat) (hT : 0<T) :
    0<adaptiveWidth R T h q B := Nat.mul_pos hT (Nat.pow_pos (by decide))

theorem width_ge_base (R T h q B : Nat) :
    T≤adaptiveWidth R T h q B := by
  unfold adaptiveWidth
  have h : 1≤2^((B-(R*q).log2)-(B-(R*q).log2)/h) :=
    Nat.pow_pos (by decide)
  simpa using Nat.mul_le_mul_left T h

theorem block_cap_scaled (n D M B T : Nat) :
    M*2^B*windowCap n D M (2^B) T≤2*D*n.log2*phi M*(T+M) := by
  unfold windowCap
  calc
    _ ≤ D*n.log2*(2*T+2*M)*phi M := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    _ = _ := by
      rw [←Nat.mul_add]
      ac_rfl

/-- Lift a local window cap to a single global dyadic common scale. -/
theorem adaptive_block_scaled {n D M R T h q B L : Nat}
    (hs : (R*q).log2≤B) (hL : B≤L) :
    M*2^L*windowCap n D M (2^B) (adaptiveWidth R T h q B) ≤
      2*D*n.log2*phi M*(T+M)*2^(L-(R*q).log2-(B-(R*q).log2)/h) := by
  let s := (R*q).log2
  let d := B-s
  let e := d-d/h
  have hd : d≤L-s := by omega
  have he : d/h≤d := Nat.div_le_self _ _
  have hpow : 2^(L-B)*2^B=2^L := Nat.pow_sub_mul_pow _ hL
  have hpow' : 2^(L-B)*2^e=2^(L-s-d/h) := by
    rw [←Nat.pow_add]
    congr 1
    omega
  have hmono : 2^(L-B)≤2^(L-s-d/h) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hw : adaptiveWidth R T h q B=T*2^e := rfl
  have hc := block_cap_scaled n D M B (adaptiveWidth R T h q B)
  have hmul := Nat.mul_le_mul_left (2^(L-B)) hc
  calc
    _ = 2^(L-B)*(M*2^B*windowCap n D M (2^B) (adaptiveWidth R T h q B)) := by
      rw [←hpow]
      ac_rfl
    _ ≤ 2^(L-B)*(2*D*n.log2*phi M*(adaptiveWidth R T h q B+M)) := hmul
    _ = 2*D*n.log2*phi M*(T*2^(L-s-d/h)+M*2^(L-B)) := by
      rw [hw]
      have ht : 2^(L-B)*(T*2^e)=T*2^(L-s-d/h) := by
        rw [←hpow']
        ac_rfl
      calc
        _ = 2*D*n.log2*phi M*(2^(L-B)*(T*2^e+M)) := by ac_rfl
        _ = 2*D*n.log2*phi M*(2^(L-B)*(T*2^e)+M*2^(L-B)) := by
          rw [Nat.mul_add (2^(L-B)),Nat.mul_comm (2^(L-B)) M]
        _ = _ := by rw [ht]
    _ ≤ 2*D*n.log2*phi M*(T*2^(L-s-d/h)+M*2^(L-s-d/h)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left M hmono) _)
    _ = _ := by rw [←Nat.add_mul]; dsimp [s,d]; ac_rfl


/-- All independent window centers in all blocks of ONE label are
paid from one geometric envelope, even for near-linear widths. -/
theorem adaptive_label_budget {n D M R T h q L : Nat}
    (hh : 0<h) (hsL : (R*q).log2≤L) (bs : List Nat) (hnd : bs.Nodup)
    (hb : ∀ B∈bs, (R*q).log2≤B ∧ B≤L) :
    R*q*M*sumBy (fun B => windowCap n D M (2^B)
      (adaptiveWidth R T h q B)) bs ≤
      8*h*D*n.log2*phi M*(T+M) := by
  let s := (R*q).log2
  let F (B : Nat) := windowCap n D M (2^B) (adaptiveWidth R T h q B)
  let ds := bs.map (fun B => B-s)
  have hds : ds.Nodup := by
    unfold ds
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hnd)
    intro B C hB hC hne he
    have hb' := (hb B hB).1
    have hc' := (hb C hC).1
    exact hne (by omega)
  have hbound : ∀ d∈ds, d≤L-s := by
    intro d hd
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hd
    have h := (hb B hB).2
    omega
  have hg := grouped_geom (L-s) h hh ds hds hbound
  change sumBy (fun d => 2^(L-s-d/h)) (bs.map (fun B => B-s))≤_ at hg
  rw [sumBy_map'] at hg
  have hpoint : ∀ B∈bs,
      M*2^L*F B≤2*D*n.log2*phi M*(T+M)*2^(L-s-(B-s)/h) := by
    intro B hB
    exact adaptive_block_scaled (hb B hB).1 (hb B hB).2
  have hsum := sumBy_le _ _ bs hpoint
  rw [sumBy_mul_left,sumBy_mul_left] at hsum
  have hfinal : M*2^L*sumBy F bs≤
      (4*h*D*n.log2*phi M*(T+M))*2^(L-s) := by
    calc
      _ ≤ 2*D*n.log2*phi M*(T+M)*sumBy (fun B => 2^(L-s-(B-s)/h)) bs := hsum
      _ ≤ 2*D*n.log2*phi M*(T+M)*(2*h*2^(L-s)) := Nat.mul_le_mul_left _ hg
      _ = _ := by rw [show (4:Nat)=2*2 by decide]; ac_rfl
  have hq : R*q≤2^s*2 := by
    have hlt := Nat.lt_log2_self (n:=R*q)
    change R*q<2^(s+1) at hlt
    rw [Nat.pow_succ] at hlt
    omega
  have hpow : 2^(L-s)*2^s=2^L := Nat.pow_sub_mul_pow _ hsL
  have hq' : R*q*2^(L-s)≤2*2^L := by
    calc
      _ ≤ (2^s*2)*2^(L-s) := Nat.mul_le_mul_right _ hq
      _ = 2*(2^(L-s)*2^s) := by ac_rfl
      _ = _ := by rw [hpow]
  apply Nat.le_of_mul_le_mul_left (c:=2^L) _ (Nat.pow_pos (by decide))
  calc
    2^L*(R*q*M*sumBy F bs) = (R*q)*(M*2^L*sumBy F bs) := by ac_rfl
    _ ≤ R*q*((4*h*D*n.log2*phi M*(T+M))*2^(L-s)) := Nat.mul_le_mul_left _ hfinal
    _ = (4*h*D*n.log2*phi M*(T+M))*(R*q*2^(L-s)) := by ac_rfl
    _ ≤ (4*h*D*n.log2*phi M*(T+M))*(2*2^L) := Nat.mul_le_mul_left _ hq'
    _ = _ := by rw [show (8:Nat)=4*2 by decide]; ac_rfl

theorem dyadic_harmonic_scale {q U : Nat} (hq : 0<q) (hU : q≤U) :
    U≤2*q*(U/q) := by
  have h1 : 1≤U/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa using hU)
  have h2 := Nat.mul_le_mul_right q h1
  have h3 := Nat.lt_div_mul_add (a:=U) hq
  rw [Nat.one_mul] at h2
  have he : 2*q*(U/q)=2*(U/q*q) := by ac_rfl
  rw [he]
  omega

/-- Exact global prime/block window budget. q is counted once,
irrespective of the number of blocks and independent centers. The
finite reciprocal sum is explicit; no analytic prime estimate is
an input to this theorem. -/
theorem adaptive_global_budget {n D M R T h L : Nat}
    (hh : 0<h) (keys qs : List Nat) (label block : Nat → Nat)
    (hkeys : keys.Nodup) (hqs : qs.Nodup)
    (hlabel : ∀ i∈keys, label i∈qs)
    (huniq : ∀ i∈keys, ∀ j∈keys, label i=label j →
      block i=block j → i=j)
    (hprime : ∀ q∈qs, 0<q ∧ q≤2^L)
    (hblock : ∀ i∈keys, (R*label i).log2≤block i ∧ block i≤L) :
    2^L*R*M*sumBy (fun i => windowCap n D M (2^(block i))
      (adaptiveWidth R T h (label i) (block i))) keys ≤
      16*h*D*n.log2*phi M*(T+M)*sumBy (fun q => 2^L/q) qs := by
  let C (i : Nat) := windowCap n D M (2^(block i)) (adaptiveWidth R T h (label i) (block i))
  let fibre (q : Nat) := keys.filter (fun i => decide (label i=q))
  have hpart : sumBy C keys=sumBy (fun q => sumBy C (fibre q)) qs :=
    owner_fibre_partition keys qs label C hqs hlabel
  have hqpoint : ∀ q∈qs,
      2^L*R*M*sumBy C (fibre q)≤16*h*D*n.log2*phi M*(T+M)*(2^L/q) := by
    intro q hq
    let bs := (fibre q).map block
    have hbs : bs.Nodup := by
      unfold bs
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp_of_mem _
        (List.nodup_iff_pairwise_ne.mp (List.Pairwise.filter _ hkeys))
      intro i j hi hj hne he
      have hi' := List.mem_filter.mp hi
      have hj' := List.mem_filter.mp hj
      exact hne (huniq i hi'.1 j hj'.1
        ((of_decide_eq_true hi'.2 : label i=q).trans
          (of_decide_eq_true hj'.2 : label j=q).symm) he)
    have hb : ∀ B∈bs, (R*q).log2≤B ∧ B≤L := by
      intro B hB
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hB
      obtain ⟨hm,he⟩ := List.mem_filter.mp hi
      have h := hblock i hm
      rwa [show label i=q from of_decide_eq_true he] at h
    have he : sumBy C (fibre q)=
        sumBy (fun B => windowCap n D M (2^B) (adaptiveWidth R T h q B)) bs := by
      unfold bs
      rw [sumBy_map']
      apply sumBy_congr'
      intro i hi
      have h := (List.mem_filter.mp hi).2
      unfold C
      rw [show label i=q from of_decide_eq_true h]
    by_cases hz : bs=[]
    · simp [he,hz,sumBy]
    · obtain ⟨B,hB⟩ : ∃ B,B∈bs := by
        cases hbseq : bs with
        | nil => exact False.elim (hz hbseq)
        | cons B bs => exact ⟨B,by simp⟩
      have hs := Nat.le_trans (hb B hB).1 (hb B hB).2
      have hbudget := adaptive_label_budget (n:=n) (D:=D) (M:=M) (T:=T) hh hs bs hbs hb
      rw [←he] at hbudget
      have hscale := dyadic_harmonic_scale (hprime q hq).1 (hprime q hq).2
      calc
        _ ≤ (2*q*(2^L/q))*R*M*sumBy C (fibre q) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hscale))
        _ = (2*(2^L/q))*(R*q*M*sumBy C (fibre q)) := by ac_rfl
        _ ≤ (2*(2^L/q))*(8*h*D*n.log2*phi M*(T+M)) := Nat.mul_le_mul_left _ hbudget
        _ = _ := by rw [show (16:Nat)=2*8 by decide]; ac_rfl
  have hsum := sumBy_le _ _ qs hqpoint
  rw [sumBy_mul_left,sumBy_mul_left,←hpart] at hsum
  exact hsum


/-- Arithmetic block scale is derived from the actual row, not from
a user-chosen bound on its blocker-to-target ratio. -/
theorem actual_block_scale {n Z R q B L : Nat} {tau : Nat → Nat}
    {r : Row} (hR : 0<R) (hn : n≤2^L) (hp : r.1≤n)
    (hB : r.1.log2=B) (hl : Legal n Z R tau r q) :
    (R*q).log2≤B ∧ B≤L ∧ 0<q ∧ q≤2^L := by
  have hq : 0<q := by have := hl.1.1; omega
  have hsep := hl.2.2.2.2.2.2
  have hRp : 0<R*q := Nat.mul_pos hR hq
  have hpp : 0<r.1 := by omega
  have hs : (R*q).log2≤r.1.log2 :=
    (Nat.le_log2 (by omega : r.1≠0)).mpr
      (Nat.le_trans (Nat.log2_self_le (by omega : R*q≠0)) (by omega))
  have hL : r.1.log2≤L := by
    have he : r.1<2^(L+1) := by
      rw [Nat.pow_succ]
      have hpos : 0<2^L := Nat.pow_pos (by decide)
      omega
    have hlt := (Nat.log2_lt (by omega : r.1≠0)).mpr he
    omega
  have hqR : q≤R*q := by
    have hh := Nat.mul_le_mul_right q (show 1≤R by omega)
    simpa using hh
  exact ⟨by omega,by omega,hq,by omega⟩

/-- Variable-width packing peel. Each key keeps its original full
neighborhood and its own fixed width throughout all deletion rounds. -/
theorem exists_adaptive_packed_core (rows : List Row) (keys : List Nat)
    (edge : Row → Nat → Bool) (w : Row → Nat) (period : Nat → Row → Nat)
    (width : Nat → Nat) (K : Nat) (cap : Nat → Nat) (hkeys : keys.Nodup)
    (hnear : ∀ i∈keys, ∀ r∈fullFibre rows edge i,
      nearMass w (period i) (width i) (fullFibre rows edge i) r≤cap i) :
    ∃ rest : List Row, rest.Sublist rows ∧
      rowSum w rows≤rowSum w rest+K*sumBy cap keys ∧
      ∀ i∈keys, fullFibre rest edge i=[] ∨
        ∃ xs : List Row, xs.length=K+1 ∧
          (∀ r∈xs, r∈fullFibre rest edge i ∧ 0<w r) ∧
          xs.Pairwise (fun r s => far (period i) (width i) r s=true) := by
  obtain ⟨rest,hsub,hloss,hcore⟩ := maximal_budget_core edge w K cap rows keys hkeys
  refine ⟨rest,hsub,hloss,?_⟩
  intro i hi
  rcases hcore i hi with hz|hm
  · exact Or.inl hz
  · right
    apply pack_of_excess w (period i) (width i) (cap i) (K+1) (fullFibre rest edge i)
    · intro r hr
      have hs : (fullFibre rest edge i).Sublist (fullFibre rows edge i) := hsub.filter _
      have hn : nearMass w (period i) (width i) (fullFibre rest edge i) r≤
        nearMass w (period i) (width i) (fullFibre rows edge i) r :=
        rowSum_sublist_le w (hs.filter _)
      exact Nat.le_trans hn (hnear i hi r (hs.subset hr))
    · simpa using hm

/-- The integrated finite theorem supplies its OWN arithmetic window
caps. All legal edges survive on the retained rows. No analytic
sieve, limit, owner assignment, or local cap is a hypothesis. -/
theorem actual_adaptive_core {n Z R J D M T h L K : Nat} {tau : Nat → Nat}
    (ledger : Ledger n tau) (rows : List Row) (keys qs : List Nat)
    (edge : Row → Nat → Bool) (label block : Nat → Nat) (w : Row → Nat)
    (hR : 0<R) (hT : 0<T) (hh : 0<h) (hM : 0<M) (hJ : J≤Z)
    (hn : n≤2^L) (hnd : rows.Nodup) (hkeys : keys.Nodup) (hqs : qs.Nodup)
    (hlabel : ∀ i∈keys, label i∈qs)
    (hback : ∀ q∈qs, ∃ i∈keys, label i=q)
    (huniq : ∀ i∈keys, ∀ j∈keys, label i=label j → block i=block j → i=j)
    (hused : ∀ i∈keys, ∃ r∈rows, edge r i=true)
    (hwheel : ∀ p, Prime p → p∣M → p≤Z)
    (hrows : ∀ r∈rows, Prime r.1 ∧ r.1≤n ∧ r.2<J ∧ r.2<n/r.1 ∧
      hit n r.1 r.2<n ∧ r.1*w r≤D*r.1.log2 ∧
      (∀ p, Prime p → p∣n-hit n r.1 r.2 → Z<p))
    (hedge : ∀ r∈rows, ∀ i∈keys, edge r i=true ↔
      Legal n Z R tau r (label i) ∧ r.1.log2=block i)
    (hcomplete : ∀ r∈rows, ∀ q, Legal n Z R tau r q →
      ∃ i∈keys, label i=q ∧ block i=r.1.log2) :
    ∃ rest : List Row, rest.Sublist rows ∧
      2^L*R*M*rowSum w rows ≤ 2^L*R*M*rowSum w rest+
        K*(16*h*D*n.log2*phi M*(T+M)*sumBy (fun q => 2^L/q) qs) ∧
      (∀ r∈rest, ∀ q, Legal n Z R tau r q →
        ∃ i∈keys, label i=q ∧ block i=r.1.log2 ∧ edge r i=true) ∧
      ∀ i∈keys, fullFibre rest edge i=[] ∨
        ∃ xs : List Row, xs.length=K+1 ∧
          (∀ r∈xs, r∈fullFibre rest edge i ∧ 0<w r) ∧
          xs.Pairwise (fun r s =>
            hit n r.1 r.2+adaptiveWidth R T h (label i) (block i)*label i≤hit n s.1 s.2 ∨
            hit n s.1 s.2+adaptiveWidth R T h (label i) (block i)*label i≤hit n r.1 r.2) ∧
          (xs.map Prod.fst).Nodup := by
  let width (i : Nat) := adaptiveWidth R T h (label i) (block i)
  let cap (i : Nat) := windowCap n D M (2^(block i)) (width i)
  have hscale : ∀ i∈keys, (R*label i).log2≤block i ∧ block i≤L ∧
      0<label i ∧ label i≤2^L := by
    intro i hi
    obtain ⟨r,hr,he⟩ := hused i hi
    obtain ⟨hl,hB⟩ := (hedge r hr i hi).mp he
    exact actual_block_scale hR hn (hrows r hr).2.1 hB hl
  have hprime : ∀ q∈qs, 0<q ∧ q≤2^L := by
    intro q hq
    obtain ⟨i,hi,he⟩ := hback q hq
    have hh := (hscale i hi).2.2
    rwa [he] at hh
  have hbudget := adaptive_global_budget (n:=n) (D:=D) (M:=M) (R:=R)
    (T:=T) (L:=L) hh keys qs label block hkeys hqs hlabel huniq hprime
      (fun i hi => ⟨(hscale i hi).1,(hscale i hi).2.1⟩)
  change 2^L*R*M*sumBy cap keys≤_ at hbudget
  have hnear : ∀ i∈keys, ∀ r∈fullFibre rows edge i,
      nearMass w (actualPeriod n tau (label i)) (width i) (fullFibre rows edge i) r≤cap i := by
    intro i hi r _
    have hPpos : 0 < 2^(block i) := Nat.pow_pos (by decide)
    refine actual_near_cap (R:=R) (P:=2^(block i)) (D:=D) (T:=width i) ledger
      (fullFibre rows edge i) w (List.Pairwise.filter _ hnd) hM hPpos hwheel ?_ r
    intro s hs
    obtain ⟨hm,he⟩ := List.mem_filter.mp hs
    obtain ⟨hl,hB⟩ := (hedge s hm i hi).mp he
    obtain ⟨hp,hpn,hjJ,hj,ha,hw,hrough⟩ := hrows s hm
    have hP : 2^(block i)≤s.1 := by
      rw [←hB]
      exact Nat.log2_self_le (by have := hp.1; omega)
    exact ⟨hp,hP,hj,ha,hl,hw,hrough⟩
  obtain ⟨rest,hsub,hloss,hcore⟩ := exists_adaptive_packed_core rows keys edge w
    (fun i => actualPeriod n tau (label i)) width K cap hkeys hnear
  refine ⟨rest,hsub,?_,?_,?_⟩
  · calc
      _ ≤ (2^L*R*M)*(rowSum w rest+K*sumBy cap keys) :=
        Nat.mul_le_mul_left _ hloss
      _ = 2^L*R*M*rowSum w rest+K*(2^L*R*M*sumBy cap keys) := by
        rw [Nat.mul_add]
        congr 1 <;> ac_rfl
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left K hbudget) _
  · intro r hr q hq
    have hm := hsub.subset hr
    obtain ⟨i,hi,hl,hb⟩ := hcomplete r hm q hq
    refine ⟨i,hi,hl,hb,(hedge r hm i hi).mpr ⟨?_,hb.symm⟩⟩
    rw [hl]
    exact hq
  · intro i hi
    rcases hcore i hi with hz|⟨xs,hlen,hmem,hsep⟩
    · exact Or.inl hz
    · right
      have hx : ∀ r∈xs, r.2<J ∧ r.2<n/r.1 ∧ hit n r.1 r.2<n ∧
          Legal n Z R tau r (label i) := by
        intro r hr
        obtain ⟨hm,he⟩ := List.mem_filter.mp (hmem r hr).1
        have h' := hsub.subset hm
        obtain ⟨_,_,hjJ,hj,ha,_,_⟩ := hrows r h'
        exact ⟨hjJ,hj,ha,((hedge r h' i hi).mp he).1⟩
      obtain ⟨r,hr,he⟩ := hused i hi
      have hqZ := ((hedge r hr i hi).mp he).1.2.2.2.1
      have hqJ : J<label i := by omega
      have hwidth : 0<width i := width_positive R T h (label i) (block i) hT
      refine ⟨xs,hlen,hmem,?_,legal_pack_distinct_targets (Z:=Z) (R:=R)
        hwidth hqJ xs (fun r hr => ⟨(hx r hr).1,(hx r hr).2.1,(hx r hr).2.2.2⟩) hsep⟩
      apply List.Pairwise.imp_of_mem _ hsep
      intro r s hr hs hf
      exact far_actual_gap ledger (hx r hr).2.1 (hx s hs).2.1
        (hx r hr).2.2.1 (hx s hs).2.2.1 (hx r hr).2.2.2 (hx s hs).2.2.2 hf

/-- Fixed-width and adaptive separation differ on a certified actual
same-block triple, not just on invented period coordinates. -/
theorem actual126_adaptive_strict :
    adaptiveWidth 1 2 2 5 4=4 ∧
      tupleEnergy (fun _ => 1) (actualPeriod 126 tau126 5) 2 3 triple126=6 ∧
      tupleEnergy (fun _ => 1) (actualPeriod 126 tau126 5)
        (adaptiveWidth 1 2 2 5 4) 3 triple126=0 := by
  have h5 := actual126_acquisitions.1
  have h1 : actualPeriod 126 tau126 5 (17,2)=8 := by unfold actualPeriod; rw [h5]; decide
  have h2 : actualPeriod 126 tau126 5 (19,1)=6 := by unfold actualPeriod; rw [h5]; decide
  have h3 : actualPeriod 126 tau126 5 (23,0)=2 := by unfold actualPeriod; rw [h5]; decide
  have hw : adaptiveWidth 1 2 2 5 4=4 := by decide
  refine ⟨hw,actual126_triple_energy.1,?_⟩
  rw [hw]
  simp [triple126,tupleEnergy,far,rowSum,h1,h2,h3]


/-- A concrete noninitial wheel interval with excluded nonunits. -/
theorem shifted_wheel_control : pool 12 8 2 6=[7] ∧ phi 6=2 := by decide

/-- The geometric bill requires unique (label,block) keys. Nine
copies of one key violate the claimed global bound without this. -/
theorem duplicate_key_falsifier :
    2^6*1*1*sumBy (fun _ => windowCap 64 64 1 2
      (adaptiveWidth 1 1 1 2 1)) (List.range 9) >
      16*1*64*Nat.log2 64*phi 1*(1+1)*sumBy (fun q => 2^6/q) [2] := by decide

#print axioms pool_mem
#print axioms pool_nodup
#print axioms quotient_window
#print axioms residue_coprime
#print axioms grid_length
#print axioms pool_card
#print axioms pool_scaled_card
#print axioms legal_quotient
#print axioms quotient_wheel_coprime
#print axioms rowSum_mul_left
#print axioms rowSum_map_fst
#print axioms fixed_block_budget
#print axioms sumBy_const
#print axioms actual_window_budget
#print axioms near_filter_eq
#print axioms actual_near_cap
#print axioms sumBy_subset_le
#print axioms sumBy_append
#print axioms sumBy_map'
#print axioms geom_range_exact
#print axioms geom_range
#print axioms div_fibre_card
#print axioms grouped_geom
#print axioms width_positive
#print axioms width_ge_base
#print axioms block_cap_scaled
#print axioms adaptive_block_scaled
#print axioms adaptive_label_budget
#print axioms dyadic_harmonic_scale
#print axioms adaptive_global_budget
#print axioms actual_block_scale
#print axioms exists_adaptive_packed_core
#print axioms actual_adaptive_core
#print axioms actual126_adaptive_strict
#print axioms shifted_wheel_control
#print axioms duplicate_key_falsifier

end Erdos460.AdaptiveWheel
