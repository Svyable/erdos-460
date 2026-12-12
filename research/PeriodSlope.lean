import OwnerCuts

namespace Erdos460.PeriodSlope
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts

def gap (x y : Nat) : Nat := (x-y)+(y-x)

theorem gap_le {x y H : Nat} (hx : x≤H) (hy : y≤H) : gap x y≤H := by
  unfold gap
  omega

theorem gap_pos {x y : Nat} (h : x≠y) : 0<gap x y := by
  unfold gap
  omega

theorem gap_scale (t x y : Nat) : gap (t*x) (t*y)=t*gap x y := by
  unfold gap
  rw [Nat.mul_add,Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]

theorem coprime_smaller {p t : Nat} (hp : Prime p) (ht : 0<t) (hlt : t<p) :
    Nat.Coprime p t := by
  apply (coprime_iff_no_common_prime (by have := hp.1; omega : 0<p)).mpr
  intro q hq hqp hqt
  rcases hp.2 q hqp with h|h
  · have := hq.1
    omega
  · subst q
    have := Nat.le_of_dvd ht hqt
    omega

theorem coprime_primes {p r : Nat} (hp : Prime p) (hr : Prime r) (hne : p≠r) :
    Nat.Coprime p r := by
  apply (coprime_iff_no_common_prime (by have := hp.1; omega : 0<p)).mpr
  intro q hq hqp hqr
  have he := (hp.2 q hqp).resolve_left (by have := hq.1; omega)
  have hf := (hr.2 q hqr).resolve_left (by have := hq.1; omega)
  exact hne (he.symm.trans hf)

/-- Both actual hits of one target p from a common base b imply a
divisor of the signed difference of the two progression periods. -/
theorem period_gap_dvd {n b p q s k l : Nat}
    (hk : b+k*q<n) (hl : b+l*s<n)
    (h1 : p∣n-(b+k*q)) (h2 : p∣n-(b+l*s)) :
    p∣gap (k*q) (l*s) := by
  have ha := Nat.dvd_sub h1 h2
  have hb := Nat.dvd_sub h2 h1
  rw [show n-(b+k*q)-(n-(b+l*s))=l*s-k*q by omega] at ha
  rw [show n-(b+l*s)-(n-(b+k*q))=k*q-l*s by omega] at hb
  exact Nat.dvd_add hb ha

def slope (k l : Nat) : Nat × Nat := (k/k.gcd l,l/k.gcd l)

theorem slope_coords {k l : Nat} (hk : 0<k) (hl : 0<l) :
    0<(slope k l).1 ∧ 0<(slope k l).2 ∧
      (slope k l).1≤k ∧ (slope k l).2≤l ∧
      k.gcd l * (slope k l).1=k ∧ k.gcd l * (slope k l).2=l := by
  have hg := Nat.gcd_pos_of_pos_left l hk
  have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left k l)
  have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right k l)
  unfold slope
  dsimp
  have hp : 0<k/k.gcd l := by
    by_cases h : k/k.gcd l=0
    · rw [h,Nat.zero_mul] at h1
      omega
    · exact Nat.pos_of_ne_zero h
  have hq : 0<l/k.gcd l := by
    by_cases h : l/k.gcd l=0
    · rw [h,Nat.zero_mul] at h2
      omega
    · exact Nat.pos_of_ne_zero h
  exact ⟨hp,hq,Nat.div_le_self ..,Nat.div_le_self ..,
    by rw [Nat.mul_comm]; exact h1,by rw [Nat.mul_comm]; exact h2⟩

theorem normalized_gap_dvd {n b p q s k l : Nat}
    (hp : Prime p) (hk : 0<k) (hl : 0<l) (hkp : k<p)
    (hd1 : b+k*q<n) (hd2 : b+l*s<n)
    (h1 : p∣n-(b+k*q)) (h2 : p∣n-(b+l*s)) :
    p∣gap ((slope k l).1*q) ((slope k l).2*s) := by
  have hg := Nat.gcd_pos_of_pos_left l hk
  have hgle := Nat.le_of_dvd hk (Nat.gcd_dvd_left k l)
  obtain ⟨_,_,_,_,he,hf⟩ := slope_coords hk hl
  have h := period_gap_dvd hd1 hd2 h1 h2
  have he1 : k*q=k.gcd l*((slope k l).1*q) := by rw [←Nat.mul_assoc,he]
  have he2 : l*s=k.gcd l*((slope k l).2*s) := by rw [←Nat.mul_assoc,hf]
  rw [he1,he2,gap_scale] at h
  exact (coprime_smaller hp hg (by omega)).dvd_of_dvd_mul_left h

/-- A common normalized nonzero period slope forces the product of
distinct target primes to divide a single bounded integer. -/
theorem slope_collision_bound {n b p r q s k l i j H : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p≠r)
    (hk : 0<k) (hl : 0<l) (hi : 0<i) (hj : 0<j)
    (hkp : k<p) (hir : i<r)
    (hd1 : b+k*q<n) (hd2 : b+l*s<n)
    (hd3 : b+i*q<n) (hd4 : b+j*s<n)
    (h1 : p∣n-(b+k*q)) (h2 : p∣n-(b+l*s))
    (h3 : r∣n-(b+i*q)) (h4 : r∣n-(b+j*s))
    (hH1 : k*q≤H) (hH2 : l*s≤H)
    (hne : k*q≠l*s) (hslope : slope k l=slope i j) :
    p*r≤H := by
  let x := (slope k l).1*q
  let y := (slope k l).2*s
  obtain ⟨_,_,hk1,hl1,he,hf⟩ := slope_coords hk hl
  have hxy : x≠y := by
    intro hz
    have h1' : k*q=k.gcd l*x := by dsimp [x]; rw [←Nat.mul_assoc,he]
    have h2' : l*s=k.gcd l*y := by dsimp [y]; rw [←Nat.mul_assoc,hf]
    rw [h1',h2',hz] at hne
    exact hne rfl
  have hpdiv : p∣gap x y := normalized_gap_dvd hp hk hl hkp hd1 hd2 h1 h2
  have hrdiv := normalized_gap_dvd hr hi hj hir hd3 hd4 h3 h4
  rw [←hslope] at hrdiv
  have hprod := (coprime_primes hp hr hpr).mul_dvd_of_dvd_of_dvd hpdiv hrdiv
  have hx : x≤H := Nat.le_trans (Nat.mul_le_mul_right q hk1) hH1
  have hy : y≤H := Nat.le_trans (Nat.mul_le_mul_right s hl1) hH2
  exact Nat.le_trans (Nat.le_of_dvd (gap_pos hxy) hprod) (gap_le hx hy)

/-- At an actual same-owner pair of blocker primes, equal offsets
can occur only at a common multiple of both primes. -/
theorem equal_offset_product {n b q s k l : Nat} {tau : Nat→Nat}
    (h : Ledger n tau) (hq : Prime q) (hs : Prime s) (hne : q≠s)
    (hqb : tau q=b) (hsb : tau s=b)
    (hb : b<n) (hk : 0<k) (he : k*q=l*s) :
    q*s∣n-b ∧ q*s≤k*q := by
  have h1 := h.incidence q hq (by omega : tau q<n)
  have h2 := h.incidence s hs (by omega : tau s<n)
  rw [hqb] at h1
  rw [hsb] at h2
  have hc := coprime_primes hq hs hne
  have hd1 : q∣k*q := Nat.dvd_mul_left _ _
  have hd2 : s∣k*q := by rw [he]; exact Nat.dvd_mul_left _ _
  exact ⟨hc.mul_dvd_of_dvd_of_dvd h1 h2,
    Nat.le_of_dvd (Nat.mul_pos hk (by have := hq.1; omega))
      (hc.mul_dvd_of_dvd_of_dvd hd1 hd2)⟩

/-- In a target block with a common base owner and H<q*s,
a common target supported by both labels necessarily has nonzero gap. -/
theorem actual_slope_separation {n b p r q s k l i j H : Nat} {tau : Nat→Nat}
    (h : Ledger n tau) (hq : Prime q) (hs : Prime s) (hqs : q≠s)
    (hqb : tau q=b) (hsb : tau s=b)
    (hp : Prime p) (hr : Prime r) (hpr : p≠r)
    (hk : 0<k) (hl : 0<l) (hi : 0<i) (hj : 0<j)
    (hkp : k<p) (hir : i<r)
    (hd1 : b+k*q<tau p) (hd2 : b+l*s<tau p)
    (hd3 : b+i*q<tau r) (hd4 : b+j*s<tau r)
    (h1 : p∣n-(b+k*q)) (h2 : p∣n-(b+l*s))
    (h3 : r∣n-(b+i*q)) (h4 : r∣n-(b+j*s))
    (hH1 : k*q≤H) (hH2 : l*s≤H)
    (hHq : H<q*s) (hHp : H<p*r) :
    slope k l≠slope i j := by
  have hpn := h.bounded p
  have hrn := h.bounded r
  have hne : k*q≠l*s := by
    intro he
    have hp := (equal_offset_product h hq hs hqs hqb hsb (by omega) hk he).2
    omega
  intro he
  have hb := slope_collision_bound hp hr hpr hk hl hi hj hkp hir
    (by omega) (by omega) (by omega) (by omega) h1 h2 h3 h4 hH1 hH2 hne he
  omega

/-- The period is recovered from an actual legal row, not chosen. -/
def period (n : Nat) (tau : Nat→Nat) (p j q : Nat) : Nat :=
  (hit n p j-tau q)/q

theorem legal_period_spec {n Z R p j q J : Nat} {tau : Nat→Nat}
    (h : Ledger n tau) (hp : Prime p) (hj : j<J) (hJ : J≤Z)
    (hjvalid : j<n/p) (hd : hit n p j<tau p)
    (hl : Legal n Z R tau (p,j) q) :
    0<period n tau p j q ∧ period n tau p j q<p ∧
      tau q+period n tau p j q*q=hit n p j ∧ p∣n-hit n p j := by
  have hpn := h.bounded p
  have hqt : tau q < hit n p j := hl.2.2.2.2.2.1
  have hqZ := hl.2.2.2.1
  have hdn : hit n p j<n := by omega
  have hqd := legal_owner_progression h (r:=(p,j)) hjvalid hdn hl
  have he := Nat.div_mul_cancel hqd
  change period n tau p j q*q=hit n p j-tau q at he
  have hk : 0<period n tau p j q := by
    by_cases hz : period n tau p j q=0
    · rw [hz,Nat.zero_mul] at he
      omega
    · exact Nat.pos_of_ne_zero hz
  have hhit : hit n p j < (j+1)*p := by
    have hm := Nat.mod_lt n (by have := hp.1; omega : 0<p)
    unfold hit
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hmul := Nat.mul_le_mul_right p (show j+1≤q by omega)
  have hsmall : period n tau p j q*q < p*q := by
    rw [Nat.mul_comm p q]
    omega
  have hkp := Nat.lt_of_mul_lt_mul_right hsmall
  refine ⟨hk,hkp,by omega,?_⟩
  rw [hit_factor hjvalid]
  exact Nat.dvd_mul_right _ _

/-- Both rows may occur in different slots. The bridge keeps the
original Legal predicate and the actual target's acquisition deadline. -/
theorem legal_slope_separation {n Z R J H b q s p r i j u v : Nat}
    {tau : Nat→Nat}
    (h : Ledger n tau) (hqs : q≠s)
    (hqb : tau q=b) (hsb : tau s=b)
    (hp : Prime p) (hr : Prime r) (hpr : p≠r)
    (hJ : J≤Z)
    (hpi : i<J ∧ i<n/p ∧ hit n p i<tau p ∧ hit n p i≤H)
    (hpj : j<J ∧ j<n/p ∧ hit n p j<tau p ∧ hit n p j≤H)
    (hru : u<J ∧ u<n/r ∧ hit n r u<tau r)
    (hrv : v<J ∧ v<n/r ∧ hit n r v<tau r)
    (h1 : Legal n Z R tau (p,i) q) (h2 : Legal n Z R tau (p,j) s)
    (h3 : Legal n Z R tau (r,u) q) (h4 : Legal n Z R tau (r,v) s)
    (hHq : H<q*s) (hHp : H<p*r) :
    slope (period n tau p i q) (period n tau p j s) ≠
      slope (period n tau r u q) (period n tau r v s) := by
  obtain ⟨hk,hkp,hki,hpd⟩ := legal_period_spec h hp hpi.1 hJ hpi.2.1 hpi.2.2.1 h1
  obtain ⟨hl,_,hlj,hpd'⟩ := legal_period_spec h hp hpj.1 hJ hpj.2.1 hpj.2.2.1 h2
  obtain ⟨ha,har,hau,hrd⟩ := legal_period_spec h hr hru.1 hJ hru.2.1 hru.2.2 h3
  obtain ⟨hc,_,hcv,hrd'⟩ := legal_period_spec h hr hrv.1 hJ hrv.2.1 hrv.2.2 h4
  rw [hqb] at hki hau
  rw [hsb] at hlj hcv
  apply actual_slope_separation (H:=H) h h1.1 h2.1 hqs hqb hsb hp hr hpr hk hl ha hc hkp har
  · rw [hki]; exact hpi.2.2.1
  · rw [hlj]; exact hpj.2.2.1
  · rw [hau]; exact hru.2.2
  · rw [hcv]; exact hrv.2.2
  · rwa [hki]
  · rwa [hlj]
  · rwa [hau]
  · rwa [hcv]
  · omega
  · omega
  · exact hHq
  · exact hHp

/-- A simple finite rectangle containing all positive slope pairs. -/
def rectangle (U V : Nat) : List (Nat×Nat) :=
  (List.range U).flatMap fun u => (List.range V).map fun v => (u+1,v+1)

theorem rectangle_mem {U V u v : Nat} (hu : 0<u) (huU : u≤U)
    (hv : 0<v) (hvV : v≤V) : (u,v)∈rectangle U V := by
  unfold rectangle
  apply List.mem_flatMap.mpr
  refine ⟨u-1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  exact ⟨v-1,List.mem_range.mpr (by omega),by congr <;> omega⟩

theorem rectangle_length (U V : Nat) : (rectangle U V).length=U*V := by
  unfold rectangle
  rw [List.length_flatMap]
  simp only [List.length_map,List.length_range]
  have h : ∀ xs : List Nat, (xs.map (fun _ => V)).sum=xs.length*V := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.succ_mul]
      omega
  rw [h,List.length_range]

/-- Codegree bound for a same-owner pair in a common target block.
The inventory consists of DISTINCT targets, not row occurrences.
No claim that every pair of legal labels satisfies the large-product
hypothesis; same-offset overlaps are excluded explicitly. -/
theorem same_owner_codegree {n Z R J H b q s U V P : Nat}
    {tau : Nat→Nat} (h : Ledger n tau) (hqs : q≠s)
    (hqb : tau q=b) (hsb : tau s=b) (hJ : J≤Z)
    (hHq : H<q*s) (hHP : H<P*P)
    (ps : List Nat) (hnd : ps.Nodup) (i j : Nat→Nat)
    (hrow : ∀ p∈ps, Prime p ∧ P≤p ∧
      i p<J ∧ i p<n/p ∧ hit n p (i p)<tau p ∧ hit n p (i p)≤H ∧
      j p<J ∧ j p<n/p ∧ hit n p (j p)<tau p ∧ hit n p (j p)≤H ∧
      Legal n Z R tau (p,i p) q ∧ Legal n Z R tau (p,j p) s ∧
      period n tau p (i p) q≤U ∧ period n tau p (j p) s≤V) :
    ps.length≤U*V := by
  let f (p : Nat) := slope (period n tau p (i p) q) (period n tau p (j p) s)
  have hmap : (ps.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hnd)
    intro p r hp hr hpr he
    obtain ⟨hp',hpP,hi,hiv,hil,hih,hj,hjv,hjl,hjh,hpq,hps,_,_⟩ := hrow p hp
    obtain ⟨hr',hrP,hu,huv,hul,_,hv,hvv,hvl,_,hrq,hrs,_,_⟩ := hrow r hr
    have hHr : H<p*r := Nat.lt_of_lt_of_le hHP (Nat.mul_le_mul hpP hrP)
    exact legal_slope_separation h hqs hqb hsb hp' hr' hpr hJ
      ⟨hi,hiv,hil,hih⟩ ⟨hj,hjv,hjl,hjh⟩ ⟨hu,huv,hul⟩ ⟨hv,hvv,hvl⟩
      hpq hps hrq hrs hHq hHr he
  have hsub : ps.map f ⊆ rectangle U V := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hp',_,hi,hiv,hil,_,hj,hjv,hjl,_,hpq,hps,hU,hV⟩ := hrow p hp
    have hk := (legal_period_spec h hp' hi hJ hiv hil hpq).1
    have hl := (legal_period_spec h hp' hj hJ hjv hjl hps).1
    obtain ⟨hu,hv,huU,hvV,_,_⟩ := slope_coords hk hl
    exact rectangle_mem hu (Nat.le_trans huU hU) hv (Nat.le_trans hvV hV)
  have hh := hmap.length_le_of_subset hsub
  rwa [List.length_map,rectangle_length] at hh

/-- A finite prefix can certify the actual acquisition map without
a computable instance of the full noncomputable ledger. -/
theorem prefix_transport {n H : Nat} {S : Nat→Prop} (hg : Greedy n S)
    (hH : H<n) (B : List Nat)
    (hc : ∀ d : Fin (H+1), d.val∈B ↔
      ∀ a∈B, a<d.val → Nat.Coprime (n-d.val) (n-a)) :
    ∀ d≤H, S d ↔ d∈B := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    constructor
    · intro hs
      apply (hc ⟨d,by omega⟩).mpr
      intro a ha had
      exact ((hg d).mp hs).2 a had ((ih a had (by omega)).mpr ha)
    · intro hb
      apply (hg d).mpr
      refine ⟨by omega,?_⟩
      intro a had hsa
      exact (hc ⟨d,by omega⟩).mp hb a ((ih a had (by omega)).mp hsa) had

theorem owner_from_prefix {n H p b : Nat} {tau : Nat→Nat}
    (h : Ledger n tau) (hH : H<n) (B : List Nat)
    (hc : ∀ d : Fin (H+1), d.val∈B ↔
      ∀ a∈B, a<d.val → Nat.Coprime (n-d.val) (n-a))
    (hp : Prime p) (hb : b≤H) (hm : b∈B) (hdiv : p∣n-b) : tau p=b := by
  have hs := ledger_to_schedule h
  have hg := schedule_to_greedy hs
  exact (hs.owns p hp b (by omega)).mpr
    ⟨(prefix_transport hg hH B hc b hb).mpr hm,hdiv⟩

theorem late_from_prefix {n H p : Nat} {tau : Nat→Nat}
    (h : Ledger n tau) (hH : H<n) (B : List Nat)
    (hc : ∀ d : Fin (H+1), d.val∈B ↔
      ∀ a∈B, a<d.val → Nat.Coprime (n-d.val) (n-a))
    (hp : Prime p) (hno : ∀ b∈B, ¬p∣n-b) : H<tau p := by
  by_cases he : H<tau p
  · exact he
  · have htn : tau p<n := by omega
    have hs := ledger_to_schedule h
    have hg := schedule_to_greedy hs
    have hf := (hs.owns p hp (tau p) htn).mp rfl
    exact False.elim (hno _ ((prefix_transport hg hH B hc _ (by omega)).mp hf.1) hf.2)

private theorem prime_trial (p : Nat) (hp : 1<p)
    (h : ∀ d : Fin (p+1), d.val∣p → d.val=1 ∨ d.val=p) : Prime p := by
  refine ⟨hp,?_⟩
  intro d hd
  have hh := Nat.le_of_dvd (by omega : 0<p) hd
  exact h ⟨d,by omega⟩ hd

private def B274 : List Nat := [0,1,3,5,9,11,17,21,23,33,35,41,45,47,51]
private theorem cert274 : ∀ d : Fin 54, d.val∈B274 ↔
    ∀ a∈B274, a<d.val → Nat.Coprime (274-d.val) (274-a) := by decide

/-- Genuine two-target, two-label, different-slot instance in the
nonzero-gap region. This is not an abstract graph example. -/
theorem actual_274 {tau : Nat→Nat} (h : Ledger 274 tau) :
    tau 7=1 ∧ tau 13=1 ∧ 53<tau 17 ∧ 53<tau 19 ∧
    Legal 274 4 1 tau (17,2) 7 ∧ Legal 274 4 1 tau (17,3) 13 ∧
    Legal 274 4 1 tau (19,0) 7 ∧ Legal 274 4 1 tau (19,1) 13 ∧
    slope (period 274 tau 17 2 7) (period 274 tau 17 3 13)=(5,4) ∧
    slope (period 274 tau 19 0 7) (period 274 tau 19 1 13)=(1,2) := by
  have h7 := prime_trial 7 (by decide) (by decide)
  have h13 := prime_trial 13 (by decide) (by decide)
  have h17 := prime_trial 17 (by decide) (by decide)
  have h19 := prime_trial 19 (by decide) (by decide)
  have hb7 : tau 7=1 := owner_from_prefix h (by decide) B274 cert274 h7 (by decide) (by decide) (by decide)
  have hb13 : tau 13=1 := owner_from_prefix h (by decide) B274 cert274 h13 (by decide) (by decide) (by decide)
  have ht17 : 53<tau 17 := late_from_prefix h (by decide) B274 cert274 h17 (by decide)
  have ht19 : 53<tau 19 := late_from_prefix h (by decide) B274 cert274 h19 (by decide)
  refine ⟨hb7,hb13,ht17,ht19,?_,?_,?_,?_,?_,?_⟩
  · unfold Legal
    rw [hb7]
    exact ⟨h7,by decide⟩
  · unfold Legal
    rw [hb13]
    exact ⟨h13,by decide⟩
  · unfold Legal
    rw [hb7]
    exact ⟨h7,by decide⟩
  · unfold Legal
    rw [hb13]
    exact ⟨h13,by decide⟩
  · unfold period
    rw [hb7,hb13]
    decide
  · unfold period
    rw [hb7,hb13]
    decide

private def B865 : List Nat := [0,1,2,6]
private theorem cert865 : ∀ d : Fin 8, d.val∈B865 ↔
    ∀ a∈B865, a<d.val → Nat.Coprime (865-d.val) (865-a) := by decide

/-- The large-product hypothesis cannot be removed: both late targets
occur at the same rejected offset, so the normalized slope repeats.
Here H=7, J=Z=R=1, q*s=6, and H<p*r still holds. -/
theorem zero_gap_actual_865 {tau : Nat→Nat} (h : Ledger 865 tau) :
    tau 2=1 ∧ tau 3=1 ∧ 7<tau 11 ∧ 7<tau 13 ∧
    Legal 865 1 1 tau (11,0) 2 ∧ Legal 865 1 1 tau (11,0) 3 ∧
    Legal 865 1 1 tau (13,0) 2 ∧ Legal 865 1 1 tau (13,0) 3 ∧
    slope (period 865 tau 11 0 2) (period 865 tau 11 0 3)=
      slope (period 865 tau 13 0 2) (period 865 tau 13 0 3) := by
  have h2 := prime_trial 2 (by decide) (by decide)
  have h3 := prime_trial 3 (by decide) (by decide)
  have h11 := prime_trial 11 (by decide) (by decide)
  have h13 := prime_trial 13 (by decide) (by decide)
  have hb2 : tau 2=1 := owner_from_prefix h (by decide) B865 cert865 h2 (by decide) (by decide) (by decide)
  have hb3 : tau 3=1 := owner_from_prefix h (by decide) B865 cert865 h3 (by decide) (by decide) (by decide)
  have ht11 : 7<tau 11 := late_from_prefix h (by decide) B865 cert865 h11 (by decide)
  have ht13 : 7<tau 13 := late_from_prefix h (by decide) B865 cert865 h13 (by decide)
  refine ⟨hb2,hb3,ht11,ht13,?_,?_,?_,?_,?_⟩
  · unfold Legal
    rw [hb2]
    exact ⟨h2,by decide⟩
  · unfold Legal
    rw [hb3]
    exact ⟨h3,by decide⟩
  · unfold Legal
    rw [hb2]
    exact ⟨h2,by decide⟩
  · unfold Legal
    rw [hb3]
    exact ⟨h3,by decide⟩
  · unfold period
    rw [hb2,hb3]
    decide

/-- Raw offset differences equal target-prime times slot differences. -/
theorem hit_gap (n p i j : Nat) :
    gap (hit n p i) (hit n p j) = p*gap i j := by
  unfold hit gap
  rw [Nat.mul_add]
  have h1 : n%p+i*p-(n%p+j*p)=i*p-j*p := by omega
  have h2 : n%p+j*p-(n%p+i*p)=j*p-i*p := by omega
  rw [h1,h2,Nat.mul_comm i p,Nat.mul_comm j p]
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]

theorem gap_translate (b x y : Nat) : gap (b+x) (b+y)=gap x y := by
  unfold gap
  omega

/-- The unnormalized gap is gcd(periods) times the primitive gap. -/
theorem gap_slope {k l q s : Nat} (hk : 0<k) (hl : 0<l) :
    gap (k*q) (l*s) = k.gcd l * gap ((slope k l).1*q) ((slope k l).2*s) := by
  obtain ⟨_,_,_,_,he,hf⟩ := slope_coords hk hl
  have h1 : k*q=k.gcd l*((slope k l).1*q) := by rw [←Nat.mul_assoc,he]
  have h2 : l*s=k.gcd l*((slope k l).2*s) := by rw [←Nat.mul_assoc,hf]
  rw [h1,h2,gap_scale]

/-- The gcd of the two periods divides the slot difference, not merely
the much larger offset difference. A noncoincident pair has gcd < J. -/
theorem period_gcd_slot_dvd {n Z R J p i j q s : Nat} {tau : Nat→Nat}
    (h : Ledger n tau) (hp : Prime p) (hJ : J≤Z)
    (hi : i<J ∧ i<n/p ∧ hit n p i<tau p)
    (hj : j<J ∧ j<n/p ∧ hit n p j<tau p)
    (hq : Legal n Z R tau (p,i) q) (hs : Legal n Z R tau (p,j) s)
    (hb : tau q=tau s) :
    (period n tau p i q).gcd (period n tau p j s) ∣ gap i j := by
  let k := period n tau p i q
  let l := period n tau p j s
  obtain ⟨hk,hkp,hki,_⟩ := legal_period_spec h hp hi.1 hJ hi.2.1 hi.2.2 hq
  obtain ⟨hl,_,hlj,_⟩ := legal_period_spec h hp hj.1 hJ hj.2.1 hj.2.2 hs
  have hki' : tau q+k*q=hit n p i := hki
  have hlj' : tau q+l*s=hit n p j := by rw [hb]; exact hlj
  have he := hit_gap n p i j
  rw [←hki',←hlj',gap_translate,gap_slope hk hl] at he
  have hd : k.gcd l ∣ p*gap i j := ⟨_,he.symm⟩
  have hg := Nat.gcd_pos_of_pos_left l hk
  have hgl := Nat.le_of_dvd hk (Nat.gcd_dvd_left k l)
  exact (coprime_smaller hp hg (by omega : k.gcd l<p)).symm.dvd_of_dvd_mul_left hd

/-- Global injectivity of primitive periods: no dyadic H or product cutoff
is needed once the two slots of the first target differ. All target
primes exceed J by the original legal separation. -/
theorem global_slope_separation {n Z R J p r i j u v q s : Nat} {tau : Nat→Nat}
    (h : Ledger n tau) (hR : 0<R) (hp : Prime p) (hr : Prime r)
    (hpr : p≠r) (hJ : J≤Z) (hb : tau q=tau s)
    (hi : i<J ∧ i<n/p ∧ hit n p i<tau p)
    (hj : j<J ∧ j<n/p ∧ hit n p j<tau p)
    (hu : u<J ∧ u<n/r ∧ hit n r u<tau r)
    (hv : v<J ∧ v<n/r ∧ hit n r v<tau r)
    (h1 : Legal n Z R tau (p,i) q) (h2 : Legal n Z R tau (p,j) s)
    (h3 : Legal n Z R tau (r,u) q) (h4 : Legal n Z R tau (r,v) s)
    (hne : i≠j) :
    slope (period n tau p i q) (period n tau p j s) ≠
      slope (period n tau r u q) (period n tau r v s) := by
  obtain ⟨hk,hkp,hki,hpd⟩ := legal_period_spec h hp hi.1 hJ hi.2.1 hi.2.2 h1
  obtain ⟨hl,_,hlj,hpd'⟩ := legal_period_spec h hp hj.1 hJ hj.2.1 hj.2.2 h2
  obtain ⟨ha,har,hau,hrd⟩ := legal_period_spec h hr hu.1 hJ hu.2.1 hu.2.2 h3
  obtain ⟨hc,_,hcv,hrd'⟩ := legal_period_spec h hr hv.1 hJ hv.2.1 hv.2.2 h4
  let k := period n tau p i q
  let l := period n tau p j s
  let a := period n tau r u q
  let c := period n tau r v s
  have hki' : tau q+k*q=hit n p i := hki
  have hlj' : tau q+l*s=hit n p j := by rw [hb]; exact hlj
  have hau' : tau q+a*q=hit n r u := hau
  have hcv' : tau q+c*s=hit n r v := by rw [hb]; exact hcv
  have hpn := h.bounded p
  have hrn := h.bounded r
  have hpg : p∣gap ((slope k l).1*q) ((slope k l).2*s) := by
    apply normalized_gap_dvd (n:=n) (b:=tau q) hp hk hl hkp
    · rw [hki']; omega
    · rw [hlj']; omega
    · rwa [hki']
    · rwa [hlj']
  have hrg : r∣gap ((slope a c).1*q) ((slope a c).2*s) := by
    apply normalized_gap_dvd (n:=n) (b:=tau q) hr ha hc har
    · rw [hau']; omega
    · rw [hcv']; omega
    · rwa [hau']
    · rwa [hcv']
  intro he
  change slope k l=slope a c at he
  rw [←he] at hrg
  have hprod := (coprime_primes hp hr hpr).mul_dvd_of_dvd_of_dvd hpg hrg
  have hg : 0<k.gcd l := Nat.gcd_pos_of_pos_left l hk
  have heq := hit_gap n p i j
  rw [←hki',←hlj',gap_translate,gap_slope hk hl] at heq
  have hpos := Nat.mul_pos (by have := hp.1; omega : 0<p) (gap_pos hne)
  have hgap : 0<gap ((slope k l).1*q) ((slope k l).2*s) := by
    by_cases hz : gap ((slope k l).1*q) ((slope k l).2*s)=0
    · rw [hz,Nat.mul_zero] at heq
      omega
    · exact Nat.pos_of_ne_zero hz
  have hle := Nat.le_of_dvd hgap hprod
  have hg1 := Nat.mul_le_mul_right (gap ((slope k l).1*q) ((slope k l).2*s))
    (show 1≤k.gcd l by omega)
  rw [Nat.one_mul,heq] at hg1
  have hrle : r≤gap i j := Nat.le_of_mul_le_mul_left
    (Nat.le_trans hle hg1) (by have := hp.1; omega)
  have hqZ := h3.2.2.2.1
  have hsep := h3.2.2.2.2.2.2
  change R*q<r at hsep
  have hmul := Nat.mul_le_mul_right q (show 1≤R by omega)
  rw [Nat.one_mul] at hmul
  have hgJ := gap_le (show i≤J by omega) (show j≤J by omega)
  omega

/-- The rectangle bound now holds for distinct-slot common targets
globally across all blocks, without H<q*s or H<P*P. -/
theorem global_noncoincident_codegree {n Z R J q s U V : Nat}
    {tau : Nat→Nat} (h : Ledger n tau) (hR : 0<R)
    (hb : tau q=tau s) (hJ : J≤Z)
    (ps : List Nat) (hnd : ps.Nodup) (i j : Nat→Nat)
    (hrow : ∀ p∈ps, Prime p ∧ i p≠j p ∧
      i p<J ∧ i p<n/p ∧ hit n p (i p)<tau p ∧
      j p<J ∧ j p<n/p ∧ hit n p (j p)<tau p ∧
      Legal n Z R tau (p,i p) q ∧ Legal n Z R tau (p,j p) s ∧
      period n tau p (i p) q≤U ∧ period n tau p (j p) s≤V) :
    ps.length≤U*V := by
  let f (p : Nat) := slope (period n tau p (i p) q) (period n tau p (j p) s)
  have hmap : (ps.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hnd)
    intro p r hp hr hpr he
    obtain ⟨hp',hne,hi,hiv,hil,hj,hjv,hjl,hpq,hps,_,_⟩ := hrow p hp
    obtain ⟨hr',_,hu,huv,hul,hv,hvv,hvl,hrq,hrs,_,_⟩ := hrow r hr
    exact global_slope_separation h hR hp' hr' hpr hJ hb
      ⟨hi,hiv,hil⟩ ⟨hj,hjv,hjl⟩ ⟨hu,huv,hul⟩ ⟨hv,hvv,hvl⟩
      hpq hps hrq hrs hne he
  have hsub : ps.map f ⊆ rectangle U V := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hp',_,hi,hiv,hil,hj,hjv,hjl,hpq,hps,hU,hV⟩ := hrow p hp
    have hk := (legal_period_spec h hp' hi hJ hiv hil hpq).1
    have hl := (legal_period_spec h hp' hj hJ hjv hjl hps).1
    obtain ⟨hu,hv,huU,hvV,_,_⟩ := slope_coords hk hl
    exact rectangle_mem hu (Nat.le_trans huU hU) hv (Nat.le_trans hvV hV)
  have hh := hmap.length_le_of_subset hsub
  rwa [List.length_map,rectangle_length] at hh

#print axioms period_gap_dvd
#print axioms slope_coords
#print axioms normalized_gap_dvd
#print axioms slope_collision_bound
#print axioms equal_offset_product
#print axioms actual_slope_separation
#print axioms legal_period_spec
#print axioms legal_slope_separation
#print axioms rectangle_length
#print axioms same_owner_codegree
#print axioms prefix_transport
#print axioms owner_from_prefix
#print axioms late_from_prefix
#print axioms actual_274
#print axioms zero_gap_actual_865
#print axioms hit_gap
#print axioms gap_slope
#print axioms period_gcd_slot_dvd
#print axioms global_slope_separation
#print axioms global_noncoincident_codegree

end Erdos460.PeriodSlope
