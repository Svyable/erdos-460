import CausalPeeling

namespace Erdos460.DistinctPrimeRank
open Erdos460.Acquisition Erdos460.CausalPeeling

/-- Each rank step spends a new prime at the later actual selected mark.
The labels in the tail belong to strictly earlier selected marks, so
pairwise coprimality forbids reuse. -/
theorem rank_prime_chain {n q k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hn : 2∣n)
    (hw : ∀ p, Prime p → p<q → p∣n)
    (hd : Pos S d) (hm : ¬lower n k d) :
    ∃ P : List Nat, P.Nodup ∧ P.length=k ∧
      (∀ p∈P, Prime p ∧ q≤p ∧ p%2=1 ∧
        ∃ a, 0<a ∧ a≤d ∧ S a ∧ p∣n-a) ∧
      1+2*q*k+2*P.sum≤d := by
  induction k generalizing d with
  | zero =>
    exact ⟨[],List.nodup_nil,rfl,fun p hp => by simp at hp,by have := hd.1; simp; omega⟩
  | succ k ih =>
    obtain ⟨a,r,p,s,ha,har,hrd,hsa,hmA,hp,hs,hne,hpq,hsq,hpd,hsa',hprod,hpg,hsg⟩ :=
      selected_two_step_primes hg hn hw hd hm
    obtain ⟨P,hP,hlen,hlabels,hbudget⟩ := ih ⟨ha,hsa⟩ hmA
    have hnew : p ∉ P := by
      intro hmem
      obtain ⟨_,_,_,b,hb,hba,hsb,hpb⟩ := hlabels p hmem
      exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpb
        (greedy_pairwise hg hd.2 hsb (by omega : d≠b))
    have hodd : p%2=1 := by
      have hdc := ((step_fixed hg d).mpr hd).1.2.2
      by_cases he : p%2=0
      · exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2)
          (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero he) hpd) hn hdc)
      · omega
    refine ⟨p::P,List.nodup_cons.mpr ⟨hnew,hP⟩,by simp [hlen],?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with he | he
      · subst t
        exact ⟨hp,hpq,hodd,d,hd.1,by omega,hd.2,hpd⟩
      · obtain ⟨htp,htq,hto,b,hb,hba,hsb,htb⟩ := hlabels t he
        exact ⟨htp,htq,hto,b,hb,by omega,hsb,htb⟩
    · rw [List.sum_cons,Nat.mul_succ,Nat.mul_add]
      omega

theorem sum_erase_nat {L : List Nat} {m : Nat} (hm : m∈L) :
    L.sum = m+(L.erase m).sum := by
  induction L with
  | nil => simp at hm
  | cons a L ih =>
    by_cases he : a=m
    · subst a
      rw [List.erase_cons_head,List.sum_cons]
    · have hmem : m∈L := by simpa [he,Ne.symm he] using hm
      have hE : (a::L).erase m = a::L.erase m := by simp [he]
      rw [hE,List.sum_cons,List.sum_cons,ih hmem]
      omega

theorem erase_not_mem_self {L : List Nat} {m : Nat} (hL : L.Nodup) :
    m∉L.erase m := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hL
    by_cases he : a=m
    · subst a
      rwa [List.erase_cons_head]
    · have hE : (a::L).erase m = a::L.erase m := by simp [he]
      rw [hE]
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact he h.symm
      · exact ih ht h

/-- Distinct odd labels cost at least q,q+2,...,q+2(k-1). -/
theorem odd_label_sum (L : List Nat) (q : Nat)
    (hL : L.Nodup) (h : ∀ p∈L, q≤p ∧ p%2=1) :
    q*L.length+L.length*(L.length-1)≤L.sum := by
  have aux : ∀ k, ∀ (L : List Nat) (q : Nat), L.length=k → L.Nodup →
      (∀ p∈L, q≤p ∧ p%2=1) → q*k+k*(k-1)≤L.sum := by
    intro k
    induction k with
    | zero =>
      intro L q hlen hL h
      simp
    | succ k ih =>
      intro L q hlen hL h
      cases he : L.min? with
      | none =>
        have := List.min?_eq_none_iff.mp he
        simp [this] at hlen
      | some m =>
        obtain ⟨hm,hmin⟩ := List.min?_eq_some_iff.mp he
        have hm' := h m hm
        have hlen' := List.length_erase_of_mem hm
        rw [hlen] at hlen'
        have hlen'' : (L.erase m).length=k := by omega
        have htail : ∀ p∈L.erase m, q+2≤p ∧ p%2=1 := by
          intro p hp
          have hmem := List.mem_of_mem_erase hp
          have hp' := h p hmem
          have hle := hmin p hmem
          have hne : p≠m := by intro he; subst p; exact erase_not_mem_self hL hp
          exact ⟨by omega,hp'.2⟩
        have hh := ih (L.erase m) (q+2) hlen'' (hL.erase m) htail
        have hs := sum_erase_nat hm
        rw [Nat.add_mul] at hh
        have heq : (k+1)*k=k*(k-1)+2*k := by
          cases k with
          | zero => decide
          | succ t =>
            rw [show t+1-1=t by omega,Nat.mul_comm (t+1+1) (t+1),
              Nat.mul_add,Nat.mul_add]
            omega
        change q*(k+1)+(k+1)*(k+1-1)≤L.sum
        rw [show k+1-1=k by omega,heq,Nat.mul_add,Nat.mul_one]
        omega
  exact aux L.length L q rfl hL h

/-- Quadratic, rather than linear, rank obstruction.
For a selected d missed at round k, the full arithmetic chain must
spend the gaps of k distinct odd prime labels. -/
theorem missed_selected_quadratic {n q k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hn : 2∣n)
    (hw : ∀ p, Prime p → p<q → p∣n)
    (hd : Pos S d) (hm : ¬lower n k d) :
    1+4*q*k+2*k*(k-1)≤d := by
  obtain ⟨P,hP,hlen,hlabels,hcost⟩ := rank_prime_chain hg hn hw hd hm
  have hs := odd_label_sum P q hP (fun p hp => ⟨(hlabels p hp).2.1,(hlabels p hp).2.2.1⟩)
  rw [hlen] at hs
  have he : 4*q*k=2*(q*k)+2*q*k := by
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  have he' : 2*k*(k-1)=2*(k*(k-1)) := Nat.mul_assoc _ _ _
  rw [he,he']
  omega

/-- Exactness on an expanded prefix, including upper-bound decisions. -/
theorem wheel_prefix_quadratic {n q k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hn : 2∣n)
    (hw : ∀ p, Prime p → p<q → p∣n)
    (hd : d<1+4*q*k+2*k*(k-1)) :
    (lower n k d ↔ Pos S d) ∧ (upper n k d ↔ Pos S d) := by
  have hb := bracket hg k
  have hL : ∀ a, a<1+4*q*k+2*k*(k-1) → Pos S a → lower n k a := by
    intro a ha hs
    by_cases hl : lower n k a
    · exact hl
    · have := missed_selected_quadratic hg hn hw hs hl
      omega
  refine ⟨⟨hb.1 d,hL d hd⟩,⟨?_,hb.2 d⟩⟩
  intro hu
  have h := (upper_eq_step n k d).mp hu
  apply (step_fixed hg d).mp
  refine ⟨h.1,?_⟩
  intro a ha had hs
  exact h.2 a ha had (hL a (by omega) hs)

/-- At depth k all positive offsets below 2*k*k are determined,
for every even anchor, without a primorial hypothesis. -/
theorem even_prefix_square {n k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hn : 2∣n) (hd : d≤2*k*k) :
    (lower n k d ↔ Pos S d) ∧ (upper n k d ↔ Pos S d) := by
  apply wheel_prefix_quadratic (q:=2) hg hn
  · intro p hp hlt
    have := hp.1
    omega
  · cases k with
    | zero => simp at hd ⊢; omega
    | succ k =>
      have he : 2*(k+1)*(k+1) = 2*(k+1)*k+2*(k+1) := by rw [Nat.mul_add,Nat.mul_one]
      rw [he] at hd
      rw [show k+1-1=k by omega]
      omega

/-- General collision, without evenness or a wheel assumption. -/
theorem collision_prime_gap {n a d : Nat} (ha : a<d) (hd : d<n)
    (hc : ¬Nat.Coprime (n-d) (n-a)) :
    ∃ p, Prime p ∧ p∣n-d ∧ p∣n-a ∧ p≤d-a := by
  have hex : ∃ p, Prime p ∧ p∣n-d ∧ p∣n-a := by
    by_cases h : ∃ p, Prime p ∧ p∣n-d ∧ p∣n-a
    · exact h
    · exfalso
      apply hc
      apply (coprime_iff_no_common_prime (by omega : 0<n-d)).mpr
      intro p hp hpd hpa
      exact h ⟨p,hp,hpd,hpa⟩
  obtain ⟨p,hp,hpd,hpa⟩ := hex
  have hgap := Nat.dvd_sub hpa hpd
  rw [show n-a-(n-d)=d-a by omega] at hgap
  exact ⟨p,hp,hpd,hpa,Nat.le_of_dvd (by omega) hgap⟩

theorem general_rank_chain {n k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hd : Pos S d) (hm : ¬lower n k d) :
    ∃ P : List Nat, P.Nodup ∧ P.length=k ∧
      (∀ p∈P, Prime p ∧ ∃ a, 0<a ∧ a≤d ∧ S a ∧ p∣n-a) ∧
      1+2*k+P.sum≤d := by
  induction k generalizing d with
  | zero =>
    exact ⟨[],List.nodup_nil,rfl,fun p hp => by simp at hp,by have := hd.1; simp; omega⟩
  | succ k ih =>
    obtain ⟨a,r,ha,har,hrd,hsa,hmA,hrc,_,hc,hca⟩ := selected_two_step hg hd hm
    obtain ⟨p,hp,hpd,hpr,hpg⟩ := collision_prime_gap hrd ((hg d).mp hd.2).1 hc
    obtain ⟨s,hs,hsr,hsa',hsg⟩ := collision_prime_gap har hrc.2.1 hca
    obtain ⟨P,hP,hlen,hlabels,hbudget⟩ := ih ⟨ha,hsa⟩ hmA
    have hnew : p∉P := by
      intro hmem
      obtain ⟨_,b,hb,hba,hsb,hpb⟩ := hlabels p hmem
      exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpb
        (greedy_pairwise hg hd.2 hsb (by omega : d≠b))
    refine ⟨p::P,List.nodup_cons.mpr ⟨hnew,hP⟩,by simp [hlen],?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with he | he
      · subst t
        exact ⟨hp,d,hd.1,by omega,hd.2,hpd⟩
      · obtain ⟨htp,b,hb,hba,hsb,htb⟩ := hlabels t he
        exact ⟨htp,b,hb,by omega,hsb,htb⟩
    · rw [List.sum_cons,Nat.mul_succ]
      have := hs.1
      omega

theorem distinct_label_sum (L : List Nat) (q : Nat)
    (hL : L.Nodup) (h : ∀ p∈L, q≤p) :
    2*q*L.length+L.length*(L.length-1)≤2*L.sum := by
  let M := L.map (fun p => 2*p+1)
  have hn : M.Nodup := by
    unfold M List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun {a b} hne => by intro he; apply hne; omega) hL
  have hb : ∀ p∈M, 2*q+1≤p ∧ p%2=1 := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    have := h a ha
    omega
  have hh := odd_label_sum M (2*q+1) hn hb
  have hlen : M.length=L.length := List.length_map ..
  have hsum_aux : ∀ A : List Nat, (A.map (fun p => 2*p+1)).sum=2*A.sum+A.length := by
    intro A
    induction A with
    | nil => rfl
    | cons a A ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.mul_add]
      omega
  have hsum : M.sum=2*L.sum+L.length := hsum_aux L
  rw [hlen,hsum,Nat.add_mul,Nat.one_mul] at hh
  omega

/-- Quadratic rank cost at EVERY endpoint, including odd anchors. -/
theorem general_rank_quadratic {n k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hd : Pos S d) (hm : ¬lower n k d) :
    2+8*k+k*(k-1)≤2*d := by
  obtain ⟨P,hP,hlen,hlabels,hcost⟩ := general_rank_chain hg hd hm
  have hs := distinct_label_sum P 2 hP (fun p hp => by have := (hlabels p hp).1.1; omega)
  rw [hlen] at hs
  omega

theorem general_prefix_quadratic {n k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hd : 2*d<2+8*k+k*(k-1)) :
    (lower n k d ↔ Pos S d) ∧ (upper n k d ↔ Pos S d) := by
  have hb := bracket hg k
  have hL : ∀ a, 2*a<2+8*k+k*(k-1) → Pos S a → lower n k a := by
    intro a ha hs
    by_cases hl : lower n k a
    · exact hl
    · have := general_rank_quadratic hg hs hl
      omega
  refine ⟨⟨hb.1 d,hL d hd⟩,⟨?_,hb.2 d⟩⟩
  intro hu
  have h := (upper_eq_step n k d).mp hu
  apply (step_fixed hg d).mp
  refine ⟨h.1,?_⟩
  intro a ha had hs
  exact h.2 a ha had (hL a (by omega) hs)

/-- Depth O(sqrt(D)) suffices for the entire prefix through D. -/
def depth (D : Nat) : Nat := Nat.sqrt (2*D)+1

theorem depth_exact {n D d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hd : d≤D) :
    (lower n (depth D) d ↔ Pos S d) ∧ (upper n (depth D) d ↔ Pos S d) := by
  apply general_prefix_quadratic hg
  unfold depth
  have h := Nat.lt_succ_sqrt (2*D)
  let t := Nat.sqrt (2*D)
  change 2*D<(t+1)*(t+1) at h
  change 2*d<2+8*(t+1)+(t+1)*(t+1-1)
  rw [show t+1-1=t by omega]
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

noncomputable def prefixCost (n D : Nat) (S : Nat → Prop) : Rat :=
  open Classical in
  harmonic ((List.range n).filter fun d => decide (d≤D ∧ Pos S d))

theorem depth_cost_exact {n : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (D : Nat) :
    minorantCost n (depth D) D = prefixCost n D S := by
  classical
  unfold minorantCost prefixCost
  congr 1
  apply List.filter_congr
  intro d _
  by_cases hd : d≤D
  · simp [hd,(depth_exact hg hd).1]
  · simp [hd]

/-- A genuinely sublinear-depth exact all-input formulation.
This is an equivalence at full cutoff, not an asymptotic estimate. -/
theorem sublinear_depth_divergence :
    MinorantDivergence depth id ↔ TranslatedDivergence := by
  constructor
  · exact divergence_of_minorant
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,?_⟩
    intro n hn
    have hg := selected_greedy n
    have ht := hN n hn _ (greedy_to_translated hg)
    rw [anchor_round_trip hg] at ht
    change Rat.ofInt (Int.ofNat C)≤minorantCost n (depth n) n
    rw [depth_cost_exact hg]
    have he : prefixCost n n (selected n)=greedyCost n (selected n) := by
      classical
      unfold prefixCost greedyCost greedySupport
      congr 1
      apply List.filter_congr
      intro d hd
      have hdn := List.mem_range.mp hd
      simp [Pos,show d≤n by omega]
    rw [he]
    exact ht

/-- The first-hit minorant cannot improve roughness in a prefix
where every positive offset is anchor-eligible. In particular, on
prime anchors this is an exact necessary analytic subproblem. -/
theorem first_hit_eq_rough_of_clear_anchor {n d : Nat}
    (hd : 0<d) (hdn : d<n)
    (hclear : ∀ a, 0<a → a≤d → Nat.Coprime (n-a) n) :
    lower n 1 d ↔ ∀ p, Prime p → p∣n-d → d<p := by
  constructor
  · intro hl p hp hpd
    by_cases h : d<p
    · exact h
    · have hdp : p≤d := by omega
      have hne : p≠d := by
        intro he
        subst p
        have hh : d∣n := by
          have := Nat.dvd_add hpd (Nat.dvd_refl d)
          rwa [show n-d+d=n by omega] at this
        exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hh (hclear d hd (by omega))
      have hpos : 0<d-p := by omega
      have hp0 := hp.1
      have hprev : Candidate n (d-p) :=
        ⟨hpos,by omega,hclear _ hpos (by omega)⟩
      have hp' : p∣n-(d-p) := by
        rw [show n-(d-p)=n-d+p by omega]
        exact Nat.dvd_add hpd (Nat.dvd_refl p)
      exact False.elim ((first_round_iff.mp hl).2 p hp hpd _ (by omega) hprev hp')
  · exact rough_in_first hd hdn

theorem clear_anchor_of_prime {n d : Nat} (hn : Prime n)
    (hd : d<n) : ∀ a, 0<a → a≤d → Nat.Coprime (n-a) n := by
  intro a ha had
  apply (coprime_iff_no_common_prime (by omega : 0<n-a)).mpr
  intro p hp hpd hpn
  rcases hn.2 p hpn with h|h
  · have := hp.1
    omega
  · subst p
    have := Nat.le_of_dvd (by omega : 0<n-a) hpd
    omega

theorem prime_anchor_first_hit {n d : Nat} (hn : Prime n)
    (hd : 0<d) (hdn : d<n) :
    lower n 1 d ↔ ∀ p, Prime p → p∣n-d → d<p :=
  first_hit_eq_rough_of_clear_anchor hd hdn (clear_anchor_of_prime hn hdn)

/-- Every strictly nonrough first-hit offset has a concrete
small anchor divisor, rather than merely a prime factor of its mark.
This is a necessary condition, not a lower-sieve estimate. -/
theorem proper_first_hit_anchor_divisor {n d p : Nat}
    (hl : lower n 1 d) (hp : Prime p) (hpd : p∣n-d) (hsmall : p≤d) :
    ∃ s, Prime s ∧ s∣n ∧ s∣d-p ∧ s≤d-p ∧ s≠p := by
  have hd := (first_round_iff.mp hl).1
  have hne : p≠d := by
    intro h
    subst p
    have hh : d∣n := by
      have := Nat.dvd_add hpd (Nat.dvd_refl d)
      rwa [show n-d+d=n by have := hd.2.1; omega] at this
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hh hd.2.2
  have hpos : 0<d-p := by omega
  have hno := (first_round_residues.mp hl).2 p hp hpd 1 (by decide)
    (by simp; omega)
  simp only [Nat.one_mul] at hno
  have hmark : 0<n-(d-p) := by have := hd.2.1; omega
  have hex : ∃ s, Prime s ∧ s∣n-(d-p) ∧ s∣n := by
    by_cases he : ∃ s, Prime s ∧ s∣n-(d-p) ∧ s∣n
    · exact he
    · exfalso
      apply hno
      exact (coprime_iff_no_common_prime hmark).mpr (fun s hs hsd hsn => he ⟨s,hs,hsd,hsn⟩)
  obtain ⟨s,hs,hsd,hsn⟩ := hex
  have hg := Nat.dvd_sub hsn hsd
  rw [show n-(n-(d-p))=d-p by have := hd.2.1; omega] at hg
  have hsp : s≠p := by
    intro he
    subst s
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hsn hd.2.2
  exact ⟨s,hs,hsn,hg,Nat.le_of_dvd hpos hg,hsp⟩

/-- Exact aggregate first-hit obstruction on primes: the entire
strict-middle first-hit cost is literally the rough cost. -/
noncomputable def roughPrefixCost (n D : Nat) : Rat :=
  open Classical in
  harmonic ((List.range n).filter fun d => decide
    (0<d ∧ d≤D ∧ ∀ p, Prime p → p∣n-d → d<p))

theorem prime_anchor_cost {n D : Nat} (hn : Prime n) :
    minorantCost n 1 D = roughPrefixCost n D := by
  classical
  unfold minorantCost roughPrefixCost
  congr 1
  apply List.filter_congr
  intro d hd
  have hdn := List.mem_range.mp hd
  by_cases hz : 0<d
  · have he := prime_anchor_first_hit hn hz hdn
    simp [hz,he]
  · have he : ¬lower n 1 d := fun h => hz (first_round_iff.mp h).1.1
    simp [hz,he]

#print axioms rank_prime_chain
#print axioms odd_label_sum
#print axioms missed_selected_quadratic
#print axioms wheel_prefix_quadratic
#print axioms even_prefix_square
#print axioms general_rank_chain
#print axioms distinct_label_sum
#print axioms general_rank_quadratic
#print axioms general_prefix_quadratic
#print axioms depth_exact
#print axioms depth_cost_exact
#print axioms sublinear_depth_divergence
#print axioms first_hit_eq_rough_of_clear_anchor
#print axioms prime_anchor_first_hit
#print axioms proper_first_hit_anchor_divisor
#print axioms prime_anchor_cost

end Erdos460.DistinctPrimeRank
