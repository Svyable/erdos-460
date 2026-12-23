import research.CumulativeEscape

/-!
# Weighted-hole escape: finite source tariff

The only analytic obligation of the final theorem is BandSupply. In
particular no Brun--Titchmarsh estimate is hidden as an axiom. The
good-source acquisition proof is the arithmetic core of
CumulativeEscape.acquire with its quiet-mask hypothesis replaced by an
explicit unique-prime certificate. No change to Greedy.
-/

open Finset
namespace Erdos460.WeightedHoleEscape
open CumulativeEscape

/-- A prime probe can be paid by an actual proper owner if p is its
only prime divisor through its offset. -/
theorem acquire_good {n s D k p : ℕ} {A : Finset ℕ}
    (G : Greedy true n A) (hs : 0 < s) (reject : n-s ∉ A)
    (dn : D < n) (hk : 0 < k) (hp : p.Prime) (ps : s < p)
    (pn : p ∣ n-s) (bound : s+k*p ≤ D)
    (only : ∀ q : ℕ, q.Prime → q ≤ s+k*p → q ∣ n-(s+k*p) → q = p) :
    ∃ m ∈ A \ roughSet n, p ∣ n-m-s ∧ s < n-m ∧ n-m ≤ s+k*p := by
  classical
  have pk := Nat.mul_le_mul_right p (show 1 ≤ k from hk)
  rw [one_mul] at pk
  let x := n-(s+k*p)
  have eq : n-s = x+k*p := by unfold x; omega
  have px : p ∣ x := by
    have d := Nat.dvd_sub pn (dvd_mul_left p k)
    rwa [eq,Nat.add_sub_cancel] at d
  have ex : ∃ m ∈ A, x ≤ m ∧ p ∣ m := by
    by_contra h
    apply h
    refine ⟨x,?_,le_rfl,px⟩
    apply G.2.2 _ (mem_Ico.mpr (by unfold x; omega))
    · intro _
      by_contra bad
      obtain ⟨q,hq,qx,qn⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      have l := Nat.le_of_dvd (show 0 < n-x by unfold x; omega) (Nat.dvd_sub qn qx)
      have e := only q hq (by unfold x at l; omega) qx
      subst q
      have d := Nat.dvd_sub qn pn
      rw [show n-(n-s) = s by omega] at d
      exact (not_le_of_gt ps) (Nat.le_of_dvd hs d)
    · intro y hy xy
      by_contra bad
      obtain ⟨q,hq,qx,qy⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      have yn := (mem_Ico.mp (G.1.1 hy)).2
      have l := Nat.le_of_dvd (Nat.sub_pos_of_lt xy) (Nat.dvd_sub qy qx)
      have e := only q hq (by unfold x at l; omega) qx
      exact h ⟨y,hy,xy.le,e ▸ qy⟩
  obtain ⟨m,hm,xm,pm⟩ := ex
  have mn := (mem_Ico.mp (G.1.1 hm)).2
  have sm : m < n-s := by
    by_contra h
    have ne : m ≠ n-s := fun e => reject (e ▸ hm)
    have := Nat.le_of_dvd (show 0 < m-(n-s) by omega) (Nat.dvd_sub pm pn)
    omega
  have lp := Nat.le_of_dvd (Nat.sub_pos_of_lt sm) (Nat.dvd_sub pn pm)
  refine ⟨m,mem_sdiff.mpr ⟨hm,?_⟩,?_,by omega,by unfold x at xm; omega⟩
  · intro r
    have t : Rough m (n-m) := (mem_filter.mp r).2
    rcases t with e | f
    · subst m; exact hp.not_dvd_one pm
    · have := f p hp pm; omega
  · rw [show n-m-s = n-s-m by omega]
    exact Nat.dvd_sub pn pm

structure SourceRow (n s D k p : ℕ) : Prop where
  prime : p.Prime
  centre_lt : s < p
  mask_lt : k < p
  present : p ∣ n-s
  within : s+k*p ≤ D

def Good (n s k p : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ≤ s+k*p → q ∣ n-(s+k*p) → q = p

/-- Distinct good source primes pay distinct actual proper owners. -/
theorem bill_good {n s D k : ℕ} {A P : Finset ℕ}
    (G : Greedy true n A) (hs : 0 < s) (reject : n-s ∉ A)
    (dn : D < n) (hk : 0 < k)
    (rows : ∀ p ∈ P, SourceRow n s D k p)
    (good : ∀ p ∈ P, Good n s k p) :
    (∑ p ∈ P, 1 / (p:ℝ)) ≤ ((k:ℝ)+1) * gain n s D A := by
  classical
  have aux : ∀ p ∈ P, ∃ m ∈ A \ roughSet n, p ∣ n-m-s ∧ s < n-m ∧ n-m ≤ s+k*p := by
    intro p hp
    exact acquire_good G hs reject dn hk (rows p hp).prime
      (rows p hp).centre_lt (rows p hp).present (rows p hp).within
      (good p hp)
  choose! f hf using aux
  have inj : Set.InjOn f (P : Set ℕ) := by
    intro p hp q hq e
    by_contra ne
    have pr := (rows p hp).prime
    have qr := (rows q hq).prime
    have kq := (rows q hq).mask_lt
    obtain ⟨_,pd,sl,b⟩ := hf p hp
    rw [e] at pd sl b
    have c := (Nat.coprime_primes pr qr).mpr ne
    have u := Nat.le_of_dvd (by omega : 0 < n-f q-s)
      (c.mul_dvd_of_dvd_of_dvd pd (hf q hq).2.1)
    have v := Nat.mul_lt_mul_of_pos_left kq pr.pos
    rw [Nat.mul_comm p k] at v
    omega
  have sub : P.image f ⊆ (A \ roughSet n).filter fun m => s < n-m ∧ n-m ≤ D := by
    intro m h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(hf p hp).1,(hf p hp).2.2.1,
      (hf p hp).2.2.2.trans (rows p hp).within⟩
  unfold gain weight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum_of_injOn f inj sub
  · intro p hp
    have pr := (rows p hp).prime
    have sp := (rows p hp).centre_lt
    have h : 0 < n-f p := lt_trans hs (hf p hp).2.2.1
    have le : n-f p ≤ (k+1)*p := by
      rw [Nat.add_mul,Nat.one_mul]
      have := (hf p hp).2.2.2
      omega
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by exact_mod_cast pr.pos) (by positivity),
      one_mul]
    exact_mod_cast le
  · intro m _ _; positivity

def lateHoles (n s D L : ℕ) : Finset ℕ :=
  (holes n s D).filter fun q => L < q

def Edge (n s k p q : ℕ) : Prop :=
  q ≤ s+k*p ∧ q ∣ n-(s+k*p)

noncomputable def fiber (P : Finset ℕ) (n s k q : ℕ) : Finset ℕ :=
  open Classical in P.filter fun p => Edge n s k p q

/-- Every unwanted prime of a source probe is a late hole: the small
holes were absorbed by the multiplier, and present primes other than
the source are arithmetically excluded. -/
theorem unwanted_late {n s D L k p q : ℕ}
    (dn : D < n) (row : SourceRow n s D k p)
    (mask : ∀ t : ℕ, t.Prime → (t ∣ k ↔ t ∈ holes n s L))
    (hq : q.Prime) (edge : Edge n s k p q) (ne : q ≠ p) :
    q ∈ lateHoles n s D L := by
  obtain ⟨lq,qx⟩ := edge
  have bound := row.within
  have eq : n-s = (n-(s+k*p))+k*p := by omega
  have nk : ¬ q ∣ k := by
    intro d
    apply (mem_holes.mp ((mask q hq).mp d)).2.2
    rw [eq]
    exact Nat.dvd_add qx (dvd_mul_of_dvd_left d _)
  have ns : ¬ q ∣ n-s := by
    intro d
    have dv := Nat.dvd_sub d qx
    rw [eq,Nat.add_sub_cancel_left] at dv
    have dp := (hq.dvd_mul.mp dv).resolve_left nk
    exact ne (((row.prime.dvd_iff_eq hq.ne_one).mp dp).symm)
  have large : L < q := by
    by_contra h
    exact nk ((mask q hq).mpr (mem_holes.mpr ⟨hq,le_of_not_gt h,ns⟩))
  exact mem_filter.mpr ⟨mem_holes.mpr ⟨hq,lq.trans bound,ns⟩,large⟩

open Classical in
/-- Weighted union bound for a finite collection of overlapping bad classes. -/
theorem weighted_union_cover {α β : Type*} (P : Finset α) (Q : Finset β)
    (w : α → ℝ) (R : α → β → Prop)
    (hnonneg : ∀ x ∈ P, 0 ≤ w x)
    (cover : ∀ x ∈ P, ∃ y ∈ Q, R x y) :
    (∑ x ∈ P, w x) ≤ ∑ y ∈ Q, ∑ x ∈ P.filter (fun x => R x y), w x := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨y,hy,hr⟩ := cover x hx
  have hpos : ∀ z ∈ Q, 0 ≤ (if R x z then w x else 0) := by
    intro z hz
    by_cases h : R x z <;> simp [h, hnonneg x hx]
  calc
    w x = (if R x y then w x else 0) := by simp [hr]
    _ ≤ ∑ z ∈ Q, (if R x z then w x else 0) :=
      Finset.single_le_sum hpos hy

noncomputable def holeMass (n s D : ℕ) : ℝ :=
  ∑ q ∈ holes n s D, 1/(q:ℝ)

noncomputable def lateMass (n s D L : ℕ) : ℝ :=
  ∑ q ∈ lateHoles n s D L, 1/(q:ℝ)

/-- The exact source tariff. No distribution assumption except the
explicit per-hole bound. Bad probes are covered by late-hole fibers;
all remaining sources are charged injectively to actual proper owners. -/
theorem weighted_source_cover {n s D L k : ℕ} {A P : Finset ℕ} {W : ℝ}
    (G : Greedy true n A) (hs : 0 < s) (reject : n-s ∉ A)
    (dn : D < n) (hk : 0 < k)
    (mask : ∀ t : ℕ, t.Prime → (t ∣ k ↔ t ∈ holes n s L))
    (rows : ∀ p ∈ P, SourceRow n s D k p)
    (tariff : ∀ q ∈ lateHoles n s D L,
        (∑ p ∈ fiber P n s k q, 1/(p:ℝ)) ≤ W/(q:ℝ)) :
    (∑ p ∈ P, 1/(p:ℝ)) - W * lateMass n s D L ≤
      ((k:ℝ)+1) * gain n s D A := by
  classical
  let Pg := P.filter (Good n s k)
  let Pb := P.filter (fun p => ¬ Good n s k p)
  let E := lateHoles n s D L
  have goodBill := bill_good (P := Pg) G hs reject dn hk
    (fun p hp => rows p (mem_filter.mp hp).1)
    (fun p hp => (mem_filter.mp hp).2)
  have cover : ∀ p ∈ Pb, ∃ q ∈ E, Edge n s k p q := by
    intro p hp
    have hnot := (mem_filter.mp hp).2
    unfold Good at hnot
    push Not at hnot
    obtain ⟨q,hq,lq,dq,ne⟩ := hnot
    have ed : Edge n s k p q := ⟨lq,dq⟩
    exact ⟨q,unwanted_late dn (rows p (mem_filter.mp hp).1) mask hq ed ne,ed⟩
  have union := weighted_union_cover Pb E (fun p : ℕ => 1/(p:ℝ))
    (Edge n s k) (fun p hp => by positivity) cover
  change (∑ p ∈ Pb, 1/(p:ℝ)) ≤ ∑ q ∈ E, ∑ p ∈ fiber Pb n s k q, 1/(p:ℝ) at union
  have badBill : (∑ p ∈ Pb, 1/(p:ℝ)) ≤ W * lateMass n s D L := calc
    _ ≤ ∑ q ∈ E, ∑ p ∈ fiber Pb n s k q, 1/(p:ℝ) := union
    _ ≤ ∑ q ∈ E, ∑ p ∈ fiber P n s k q, 1/(p:ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        unfold fiber at hp ⊢
        obtain ⟨hpb,hedge⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(mem_filter.mp hpb).1,hedge⟩
      · intros; positivity
    _ ≤ ∑ q ∈ E, W/(q:ℝ) := Finset.sum_le_sum tariff
    _ = W * lateMass n s D L := by
      unfold lateMass
      rw [Finset.mul_sum]
      simp [E,div_eq_mul_inv]
  have split := Finset.sum_filter_add_sum_filter_not P (Good n s k)
    (fun p : ℕ => 1/(p:ℝ))
  change (∑ p ∈ Pg, 1/(p:ℝ)) + (∑ p ∈ Pb, 1/(p:ℝ)) = _ at split
  linarith

def primeWindow (T X : ℕ) : Finset ℕ :=
  (Ioc T X).filter Nat.Prime

def sourceWindow (n s T X : ℕ) : Finset ℕ :=
  (primeWindow T X).filter fun p => p ∣ n-s

/-- Discarding nonpresent source primes spends at most the entire hole mass. -/
theorem source_mass_lower (n s D T X : ℕ) (hX : X ≤ D) :
    (∑ p ∈ primeWindow T X, 1/(p:ℝ)) - holeMass n s D ≤
      ∑ p ∈ sourceWindow n s T X, 1/(p:ℝ) := by
  classical
  let Q := (primeWindow T X).filter fun p => ¬ p ∣ n-s
  have sub : Q ⊆ holes n s D := by
    intro p hp
    obtain ⟨h,nd⟩ := mem_filter.mp hp
    obtain ⟨ran,pr⟩ := mem_filter.mp h
    exact mem_holes.mpr ⟨pr,(mem_Ioc.mp ran).2.trans hX,nd⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ))
    sub (by intros; positivity)
  change (∑ p ∈ Q, 1/(p:ℝ)) ≤ holeMass n s D at hle
  have split := Finset.sum_filter_add_sum_filter_not (primeWindow T X)
    (fun p => p ∣ n-s) (fun p : ℕ => 1/(p:ℝ))
  change (∑ p ∈ sourceWindow n s T X, 1/(p:ℝ)) + (∑ p ∈ Q, 1/(p:ℝ)) = _ at split
  linarith

/-- One weighted-hole band forces selected gain whenever the supplied
prime window exceeds the exact source/exception/multiplier tariff. -/
theorem weighted_escape_one_band {n s D L T X K : ℕ} {A : Finset ℕ}
    {B C ε W : ℝ}
    (G : Greedy true n A) (hs : 0 < s) (reject : n-s ∉ A)
    (dn : D < n)
    (hK : (∏ r ∈ Icc 2 L, r) ≤ K)
    (hTs : s ≤ T) (hTk : K ≤ T) (hXD : X ≤ D)
    (hcut : s+K*X ≤ D)
    (hC : 0 ≤ C) (hW : 0 ≤ W)
    (holeCap : holeMass n s D ≤ B) (tailCap : lateMass n s D L ≤ ε)
    (tariff : ∀ k : ℕ, 0 < k → k ≤ K → ∀ q ∈ lateHoles n s D L,
      (∑ p ∈ fiber (sourceWindow n s T X) n s k q, 1/(p:ℝ)) ≤ W/(q:ℝ))
    (supply : ((K:ℝ)+1)*C + B + W*ε < ∑ p ∈ primeWindow T X, 1/(p:ℝ)) :
    C < gain n s D A := by
  classical
  obtain ⟨k,hk,hkb,mask⟩ := multiplier n s L
  have hkK := hkb.trans hK
  have rows : ∀ p ∈ sourceWindow n s T X, SourceRow n s D k p := by
    intro p hp
    obtain ⟨h,pp⟩ := mem_filter.mp hp
    obtain ⟨ran,pr⟩ := mem_filter.mp h
    obtain ⟨tl,pu⟩ := mem_Ioc.mp ran
    have mul := Nat.mul_le_mul hkK pu
    exact ⟨pr, hTs.trans_lt tl, (hkK.trans hTk).trans_lt tl, pp, by omega⟩
  have base := source_mass_lower n s D T X hXD
  have pay := weighted_source_cover G hs reject dn hk mask rows (tariff k hk hkK)
  have leak := mul_le_mul_of_nonneg_left tailCap hW
  have kR : (k:ℝ)+1 ≤ (K:ℝ)+1 := by
    exact_mod_cast Nat.add_le_add_right hkK 1
  have mult := mul_le_mul_of_nonneg_right kR hC
  by_contra hn
  have paid := mul_le_mul_of_nonneg_left (le_of_not_gt hn)
    (show 0 ≤ (k:ℝ)+1 by positivity)
  linarith

/-- Exact split of reciprocal hole mass at two cutoffs. -/
theorem holeMass_split (n s D L : ℕ) (hLD : L ≤ D) :
    holeMass n s D = holeMass n s L + lateMass n s D L := by
  classical
  have eq : (holes n s D).filter (fun q => ¬ L < q) = holes n s L := by
    ext q
    constructor
    · intro h
      obtain ⟨d,notl⟩ := mem_filter.mp h
      obtain ⟨pr,_,nd⟩ := mem_holes.mp d
      exact mem_holes.mpr ⟨pr,le_of_not_gt notl,nd⟩
    · intro h
      obtain ⟨pr,l,nd⟩ := mem_holes.mp h
      exact mem_filter.mpr ⟨mem_holes.mpr ⟨pr,l.trans hLD,nd⟩,not_lt_of_ge l⟩
  have e := Finset.sum_filter_add_sum_filter_not (holes n s D)
    (fun q => L < q) (fun q : ℕ => 1/(q:ℝ))
  rw [eq] at e
  change lateMass n s D L + holeMass n s L = holeMass n s D at e
  linarith

/-- Finite iteration. This lemma needs only a one-band implication,
not any specific sieve or distribution theorem. -/
theorem weighted_cumulative_of_band (s : ℕ) (_hs : 0 < s) {B C ε : ℝ}
    (hε : 0 < ε)
    (band : ∀ L : ℕ, ∃ D > L, ∀ n > D, ∀ A : Finset ℕ,
      Greedy true n A → n-s ∉ A → holeMass n s D ≤ B →
      lateMass n s D L ≤ ε → C < gain n s D A) :
    ∃ D : ℕ, ∀ n > D, ∀ A : Finset ℕ,
      Greedy true n A → n-s ∉ A → holeMass n s D ≤ B → C < gain n s D A := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (B / ε)
  have large : B < (J:ℝ)*ε := (div_lt_iff₀ hε).mp hJ
  have lower : ∀ j : ℕ, ∃ D : ℕ, ∀ n > D, ∀ A : Finset ℕ,
      Greedy true n A → n-s ∉ A → gain n s D A ≤ C →
      holeMass n s D ≤ B → (j:ℝ)*ε ≤ holeMass n s D := by
    intro j
    induction j with
    | zero =>
      refine ⟨0,?_⟩
      intro n hn A G rej w cap
      simp only [Nat.cast_zero,zero_mul,holeMass]
      positivity
    | succ j ih =>
      obtain ⟨L,prev⟩ := ih
      obtain ⟨D,ld,step⟩ := band L
      refine ⟨D,?_⟩
      intro n dn A G rej w cap
      have split := holeMass_split n s D L ld.le
      have hnneg : 0 ≤ lateMass n s D L := by
        unfold lateMass; positivity
      have oldCap : holeMass n s L ≤ B := by linarith
      have oldW : gain n s L A ≤ C := (gain_mono ld.le).trans w
      have old := prev n (by omega) A G rej oldW oldCap
      have late : ε < lateMass n s D L := by
        by_contra h
        exact (not_lt_of_ge w) (step n dn A G rej cap (le_of_not_gt h))
      rw [Nat.cast_succ]
      linarith
  obtain ⟨D,hD⟩ := lower J
  refine ⟨D,?_⟩
  intro n dn A G rej cap
  by_contra h
  have z := hD n dn A G rej (le_of_not_gt h) cap
  linarith

/-- Explicit analytic interface: for each fixed lower cutoff L there
exists a larger prime-window cutoff and a uniform per-hole tariff.
The finite numerical inequalities retain every parameter. -/
def BandSupply (s : ℕ) (B C ε : ℝ) : Prop :=
  ∀ L : ℕ, ∃ D T X K : ℕ, ∃ W : ℝ,
    L < D ∧ (∏ r ∈ Icc 2 L, r) ≤ K ∧
    s ≤ T ∧ K ≤ T ∧ X ≤ D ∧ s+K*X ≤ D ∧
    0 ≤ W ∧
    ((K:ℝ)+1)*C + B + W*ε < (∑ p ∈ primeWindow T X, 1/(p:ℝ)) ∧
    (∀ n > D, ∀ k : ℕ, 0 < k → k ≤ K → ∀ q ∈ lateHoles n s D L,
      (∑ p ∈ fiber (sourceWindow n s T X) n s k q, 1/(p:ℝ)) ≤ W/(q:ℝ))

/-- End-to-end reduction to the one named analytic input. The
hypothesis BandSupply is a separate theorem target, not an axiom. -/
theorem weighted_cumulative_of_supply (s : ℕ) (hs : 0 < s)
    {B C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (supply : BandSupply s B C ε) :
    ∃ D : ℕ, ∀ n > D, ∀ A : Finset ℕ,
      Greedy true n A → n-s ∉ A → holeMass n s D ≤ B → C < gain n s D A := by
  apply weighted_cumulative_of_band s hs hε
  intro L
  obtain ⟨D,T,X,K,W,ld,hK,hTs,hTk,hXD,hcut,hW,large,tariff⟩ := supply L
  refine ⟨D,ld,?_⟩
  intro n dn A G rej cap tail
  exact weighted_escape_one_band G hs rej dn hK hTs hTk hXD hcut hC hW
    cap tail (tariff n dn) large

end Erdos460.WeightedHoleEscape

#print axioms Erdos460.WeightedHoleEscape.acquire_good
#print axioms Erdos460.WeightedHoleEscape.bill_good
#print axioms Erdos460.WeightedHoleEscape.unwanted_late
#print axioms Erdos460.WeightedHoleEscape.weighted_union_cover
#print axioms Erdos460.WeightedHoleEscape.weighted_source_cover
#print axioms Erdos460.WeightedHoleEscape.source_mass_lower
#print axioms Erdos460.WeightedHoleEscape.weighted_escape_one_band
#print axioms Erdos460.WeightedHoleEscape.holeMass_split
#print axioms Erdos460.WeightedHoleEscape.weighted_cumulative_of_band
#print axioms Erdos460.WeightedHoleEscape.weighted_cumulative_of_supply
