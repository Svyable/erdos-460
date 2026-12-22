import ProblemSpec
import Oscillation

/-! A pointwise test at a rejected offset. Exceptions may move with n. -/
open Finset
namespace Erdos460.CumulativeEscape

def holes (n s D : ℕ) : Finset ℕ :=
  (Icc 2 D).filter fun q => q.Prime ∧ ¬ q ∣ n-s

theorem mem_holes {q n s D : ℕ} :
    q ∈ holes n s D ↔ q.Prime ∧ q ≤ D ∧ ¬ q ∣ n-s := by
  simp only [holes, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.2.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.two_le,h.2.1⟩,h.1,h.2.2⟩⟩

/-- Skip the exceptional prime classes by scaling the probe. -/
theorem multiplier (n s L : ℕ) :
    ∃ k, 0 < k ∧ k ≤ ∏ r ∈ Icc 2 L, r ∧
      ∀ q : ℕ, q.Prime → (q ∣ k ↔ q ∈ holes n s L) := by
  refine ⟨∏ r ∈ holes n s L, r, prod_pos ?_, ?_, ?_⟩
  · intro r hr
    exact (mem_holes.mp hr).1.pos
  · apply prod_le_prod_of_subset_of_one_le (filter_subset _ _)
    intro r hr _
    exact le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hr).1
  · intro q hq
    constructor
    · intro d
      obtain ⟨r,hr,dr⟩ := (hq.prime.dvd_finsetProd_iff id).mp d
      have e : r = q := ((mem_holes.mp hr).1.dvd_iff_eq hq.ne_one).mp dr
      exact e ▸ hr
    · exact fun h => dvd_prod_of_mem _ h

/-- A prime p larger than the rejected centre and the multiplier gets
a proper owner at s+jp with 1 ≤ j ≤ k. -/
theorem acquire {n s D L k p : ℕ} {A : Finset ℕ}
    (G : Greedy true n A) (hs : 0 < s) (reject : n-s ∉ A) (dn : D < n)
    (quiet : holes n s D ⊆ holes n s L)
    (hk : 0 < k) (mask : ∀ q : ℕ, q.Prime → (q ∣ k ↔ q ∈ holes n s L))
    (hp : p.Prime) (ps : s < p) (pl : L < p) (bound : s+k*p ≤ D) :
    ∃ m ∈ A \ roughSet n, p ∣ n-m-s ∧ s < n-m ∧ n-m ≤ s+k*p := by
  classical
  have pk := Nat.mul_le_mul_right p (show 1 ≤ k from hk)
  rw [one_mul] at pk
  have pn : p ∣ n-s := by
    by_contra h
    have := (mem_holes.mp (quiet (mem_holes.mpr ⟨hp,by omega,h⟩))).2.1
    omega
  let x := n-(s+k*p)
  have eq : n-s = x+k*p := by unfold x; omega
  have px : p ∣ x := by
    have d := Nat.dvd_sub pn (dvd_mul_left p k)
    rwa [eq,Nat.add_sub_cancel] at d
  have only : ∀ q : ℕ, q.Prime → q ≤ D → q ∣ x → q = p := by
    intro q hq le qx
    have nk : ¬ q ∣ k := by
      intro d
      apply (mem_holes.mp ((mask q hq).mp d)).2.2
      rw [eq]
      exact Nat.dvd_add qx (dvd_mul_of_dvd_left d _)
    have ns : q ∣ n-s := by
      by_contra h
      exact nk ((mask q hq).mpr (quiet (mem_holes.mpr ⟨hq,le,h⟩)))
    have d := Nat.dvd_sub ns qx
    rw [eq,Nat.add_sub_cancel_left] at d
    exact ((hp.dvd_iff_eq hq.ne_one).mp ((hq.dvd_mul.mp d).resolve_left nk)).symm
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

noncomputable def gain (n s D : ℕ) (A : Finset ℕ) : ℝ :=
  weight n ((A \ roughSet n).filter fun m => s < n-m ∧ n-m ≤ D)

theorem gain_mono {n s D Y : ℕ} {A : Finset ℕ} (h : D ≤ Y) :
    gain n s D A ≤ gain n s Y A := by
  unfold gain weight
  apply sum_le_sum_of_subset_of_nonneg
  · intro m hm
    obtain ⟨r,a,b⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨r,a,b.trans h⟩
  · intros; positivity

/-- Different source primes cannot have the same owner when they exceed k. -/
theorem bill {n s D L k : ℕ} {A P : Finset ℕ}
    (G : Greedy true n A) (hs : 0 < s) (reject : n-s ∉ A) (dn : D < n)
    (quiet : holes n s D ⊆ holes n s L)
    (hk : 0 < k) (mask : ∀ q : ℕ, q.Prime → (q ∣ k ↔ q ∈ holes n s L))
    (rows : ∀ p ∈ P, Nat.Prime p ∧ s < p ∧ L < p ∧ k < p ∧ s+k*p ≤ D) :
    (∑ p ∈ P, 1 / (p:ℝ)) ≤ ((k:ℝ)+1) * gain n s D A := by
  classical
  have aux : ∀ p ∈ P, ∃ m ∈ A \ roughSet n, p ∣ n-m-s ∧ s < n-m ∧ n-m ≤ s+k*p := by
    intro p h
    obtain ⟨pr,u,v,_,b⟩ := rows p h
    exact acquire G hs reject dn quiet hk mask pr u v b
  choose! f hf using aux
  have inj : Set.InjOn f (P : Set ℕ) := by
    intro p hp q hq e
    by_contra ne
    obtain ⟨pr,_,_,_,_⟩ := rows p hp
    obtain ⟨qr,_,_,kq,_⟩ := rows q hq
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
    exact mem_filter.mpr ⟨(hf p hp).1,(hf p hp).2.2.1, (hf p hp).2.2.2.trans (rows p hp).2.2.2.2⟩
  unfold gain weight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum_of_injOn f inj sub
  · intro p hp
    obtain ⟨pr,sp,_,_,_⟩ := rows p hp
    have h : 0 < n-f p := lt_trans hs (hf p hp).2.2.1
    have le : n-f p ≤ (k+1)*p := by
      rw [Nat.add_mul,Nat.one_mul]
      have := (hf p hp).2.2.2
      omega
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by exact_mod_cast pr.pos) (by positivity),
      one_mul]
    exact_mod_cast le
  · intro m _ _; positivity

private theorem supply (T : ℕ) (C : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ T < p) ∧ C < ∑ p ∈ P, 1 / (p:ℝ) := by
  classical
  obtain ⟨y,h⟩ := oddPrimeSum_unbounded (C + ∑ p ∈ range (T+1), 1 / (p:ℝ))
  let U := (Icc 3 y).filter Nat.Prime
  refine ⟨U \ (U ∩ range (T+1)),?_,?_⟩
  · intro p hp
    obtain ⟨u,v⟩ := mem_sdiff.mp hp
    exact ⟨(mem_filter.mp u).2,by by_contra no; exact v (mem_inter.mpr ⟨u,mem_range.mpr (by omega)⟩)⟩
  · have b := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1 / (p:ℝ))
      (show U ∩ range (T+1) ⊆ range (T+1) from inter_subset_right) (by intros; positivity)
    have e := sum_sdiff (f := fun p : ℕ => 1 / (p:ℝ)) (show U ∩ range (T+1) ⊆ U from inter_subset_left)
    change C + _ < ∑ p ∈ U, 1 / (p:ℝ) at h
    linarith

/-- A bounded proper sum forces a new exceptional prime in each prescribed
successive interval. The upper endpoint is independent of n. -/
theorem next_hole (s L : ℕ) (hs : 0 < s) (C : ℝ) :
    ∃ D > L, ∀ n > D, ∀ A, Greedy true n A → n-s ∉ A →
      gain n s D A ≤ C → ∃ q ∈ holes n s D, L < q := by
  classical
  let B := ∏ r ∈ Icc 2 L, r
  obtain ⟨P,rows,large⟩ := supply (s+L+B) (((B:ℝ)+1)*C)
  let D := L+1+s+B*(P.sup id)
  refine ⟨D,by unfold D; omega,?_⟩
  intro n dn A G reject small
  by_contra no
  have quiet : holes n s D ⊆ holes n s L := by
    intro q h
    exact mem_holes.mpr ⟨(mem_holes.mp h).1,le_of_not_gt (fun l => no ⟨q,h,l⟩),
      (mem_holes.mp h).2.2⟩
  obtain ⟨k,hk,le,mask⟩ := multiplier n s L
  change k ≤ B at le
  have pay := bill (P := P) G hs reject dn quiet hk mask (by
    intro p h
    obtain ⟨pr,l⟩ := rows p h
    have up : p ≤ P.sup id := Finset.le_sup (f := id) h
    have := Nat.mul_le_mul le up
    exact ⟨pr,by omega,by omega,by omega,by unfold D; omega⟩)
  have nn : 0 ≤ gain n s D A := ProblemSpec.weight_nonneg _ _
  exact (not_lt_of_ge (pay.trans (mul_le_mul
    (by exact_mod_cast Nat.add_le_add_right le 1) small nn (by positivity)))) large

theorem cumulative (s B : ℕ) (hs : 0 < s) (C : ℝ) :
    ∃ D, ∀ n > D, ∀ A, Greedy true n A → n-s ∉ A →
      (holes n s D).card ≤ B → C < gain n s D A := by
  suffices ∀ j : ℕ, ∃ D, ∀ n > D, ∀ A, Greedy true n A → n-s ∉ A →
      gain n s D A ≤ C → j ≤ (holes n s D).card by
    obtain ⟨D,h⟩ := this (B+1)
    exact ⟨D,fun n hn A G r cap => lt_of_not_ge fun w => by
      have := h n hn A G r w; omega⟩
  intro j
  induction j with
  | zero => exact ⟨0,fun _ _ _ _ _ _ => Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨L,prev⟩ := ih
    obtain ⟨D,ld,step⟩ := next_hole s L hs C
    refine ⟨D,?_⟩
    intro n hn A G r w
    obtain ⟨q,hq,lq⟩ := step n hn A G r w
    have sub : holes n s L ⊂ holes n s D := by
      constructor
      · intro p h
        obtain ⟨pr,pl,m⟩ := mem_holes.mp h
        exact mem_holes.mpr ⟨pr,by omega,m⟩
      · intro h
        exact (not_le_of_gt lq) (mem_holes.mp (h hq)).2.1
    exact Nat.succ_le_of_lt ((prev n (by omega) A G r ((gain_mono ld.le).trans w)).trans_lt (card_lt_card sub))

noncomputable def supported (E : Finset ℕ) (D : ℕ) : Finset ℕ :=
  open Classical in (Icc 1 D).filter fun a => ∀ q : ℕ, q.Prime → q ∣ a → q ∈ E

private theorem supp {a D : ℕ} {E : Finset ℕ} :
    a ∈ supported E D ↔ a ∈ Icc 1 D ∧ ∀ q : ℕ, q.Prime → q ∣ a → q ∈ E := by
  classical
  exact mem_filter

theorem smooth_bill (E : Finset ℕ) (D : ℕ) (pr : ∀ q ∈ E, Nat.Prime q) :
    (∑ a ∈ supported E D, 1 / (a:ℝ)) ≤ 2 ^ E.card := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    have sub : supported ∅ D ⊆ {1} := by
      intro a ha
      by_contra h
      obtain ⟨p,hp,pa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by simpa using h)
      exact notMem_empty p ((supp.mp ha).2 p hp pa)
    have := sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => 1 / (a:ℝ))
      sub (by intros; positivity)
    simpa using this
  | @insert q E nq ih =>
    let F := supported (insert q E) D
    let U := F.filter (fun a => q ∣ a)
    have hq := (pr q (mem_insert_self _ _)).two_le
    have back : ∀ a ∈ U, a/q ∈ F := by
      intro a ha
      obtain ⟨h,d⟩ := mem_filter.mp ha
      obtain ⟨ran,fac⟩ := supp.mp h
      obtain ⟨lo,hi⟩ := mem_Icc.mp ran
      refine supp.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd lo d) (by omega),
        (Nat.div_le_self a q).trans hi⟩,?_⟩
      intro p hp div
      exact fac p hp (dvd_trans div (Nat.div_dvd_of_dvd d))
    have inj : Set.InjOn (fun a : ℕ => a/q) (U : Set ℕ) := by
      intro a ha b hb e
      change a/q = b/q at e
      have t := congrArg (fun x => q*x) e
      change q*(a/q) = q*(b/q) at t
      rwa [Nat.mul_div_cancel' (mem_filter.mp ha).2,Nat.mul_div_cancel' (mem_filter.mp hb).2] at t
    have half : 2 * (∑ a ∈ U, 1 / (a:ℝ)) ≤ ∑ a ∈ F, 1 / (a:ℝ) := by
      rw [mul_sum]
      refine sum_le_sum_of_injOn (fun a => a/q) inj (image_subset_iff.mpr back) ?_ ?_
      · intro a ha
        have eq : (q:ℝ) * ((a/q : ℕ) : ℝ) = a := by
          exact_mod_cast Nat.mul_div_cancel' (mem_filter.mp ha).2
        have pos : 0 < a := (mem_Icc.mp (supp.mp (mem_filter.mp ha).1).1).1
        have v : 0 < a/q := (mem_Icc.mp (supp.mp (back a ha)).1).1
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (2:ℝ) ≤ q)
          (by positivity)).trans_eq eq
      · intros; positivity
    have sub : F \ U ⊆ supported E D := by
      intro a ha
      obtain ⟨h,notu⟩ := mem_sdiff.mp ha
      refine supp.mpr ⟨(supp.mp h).1,?_⟩
      intro p hp d
      rcases mem_insert.mp ((supp.mp h).2 p hp d) with e | t
      · exact False.elim (notu (mem_filter.mpr ⟨h,e ▸ d⟩))
      · exact t
    have rest := (sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => 1 / (a:ℝ))
      sub (by intros; positivity)).trans (ih fun r hr => pr r (mem_insert_of_mem hr))
    have bal := sum_sdiff (f := fun a : ℕ => 1 / (a:ℝ)) (show U ⊆ F from filter_subset _ _)
    rw [card_insert_of_notMem nq,pow_succ]
    change (∑ a ∈ F, 1 / (a:ℝ)) ≤ _
    linarith

/-- Rough mass strictly past the centre through D. -/
theorem rough_cap (n s D : ℕ) :
    weight n ((roughSet n).filter fun m => s < n-m ∧ n-m ≤ D) ≤
      2 ^ (holes n s D).card := by
  classical
  let T := (roughSet n).filter fun m => s < n-m ∧ n-m ≤ D
  have into : ∀ m ∈ T, n-m-s ∈ supported (holes n s D) D := by
    intro m hm
    obtain ⟨r,lo,hi⟩ := mem_filter.mp hm
    refine supp.mpr ⟨mem_Icc.mpr (by omega),?_⟩
    intro p hp d
    have l := Nat.le_of_dvd (show 0 < n-m-s by omega) d
    refine mem_holes.mpr ⟨hp,by omega,?_⟩
    intro ps
    have pm := Nat.dvd_sub ps d
    rw [show n-s-(n-m-s) = m by omega] at pm
    have rm : Rough m (n-m) := (mem_filter.mp r).2
    rcases rm with u | f
    · subst m; exact hp.not_dvd_one pm
    · have := f p hp pm; omega
  have inj : Set.InjOn (fun m : ℕ => n-m-s) (T : Set ℕ) := by
    intro a ha b hb e
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    change n-a-s = n-b-s at e
    omega
  apply le_trans _ (smooth_bill (holes n s D) D (fun _ h => (mem_holes.mp h).1))
  unfold weight
  apply sum_le_sum_of_injOn _ inj (image_subset_iff.mpr into)
  · intro a ha
    have h := (mem_filter.mp ha).2.1
    exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n-a-s by omega))
      (by exact_mod_cast Nat.sub_le (n-a) s)
  · intros; positivity


/-- The same finite cutoff works for all sufficiently large endpoints
with at most B exceptions. Both sums use exactly the interval (s,D]. -/
theorem simultaneous (s B : ℕ) (hs : 0 < s) (C : ℝ) :
    ∃ D, ∀ n > D, ∀ A, Greedy true n A → n-s ∉ A →
      (holes n s D).card ≤ B →
      (C < gain n s D A ∧ C < weight n A ∧
        weight n ((roughSet n).filter fun m => s < n-m ∧ n-m ≤ D) ≤ 2 ^ B) := by
  obtain ⟨D,h⟩ := cumulative s B hs C
  refine ⟨D,?_⟩
  intro n hn A G r b
  have l := h n hn A G r b
  refine ⟨l,l.trans_le ?_,(rough_cap n s D).trans (pow_le_pow_right₀ (by norm_num) b)⟩
  unfold gain weight
  apply sum_le_sum_of_subset_of_nonneg
  · exact (filter_subset _ _).trans sdiff_subset
  · intros; positivity

/-- Any seed with a rejected positive offset has extensions beyond
every prescribed height. All old greedy decisions are preserved. -/
theorem extend {N Z s : ℕ} {A : Finset ℕ} (seed : Greedy true N A)
    (zN : Z < N) (hs : 0 < s) (sz : s ≤ Z) (r : N-s ∉ A) (C : ℝ) (K : ℕ) :
    ∃ n D, K < n ∧ Z ≤ D ∧ D < n ∧
      (∀ p : ℕ, p.Prime → p ≤ Z → p ∣ n-N) ∧
      ∀ A', Greedy true n A' →
        (∀ d, 0 < d → d ≤ Z → (N-d ∈ A ↔ n-d ∈ A')) ∧
        C < gain n s D A' ∧
        weight n ((roughSet n).filter fun m => s < n-m ∧ n-m ≤ D) ≤
          2 ^ (holes N s Z).card := by
  classical
  obtain ⟨Y,h⟩ := cumulative s (holes N s Z).card hs C
  let D := max Z Y
  have zd : Z ≤ D := le_max_left _ _
  have yd : Y ≤ D := le_max_right _ _
  let P := (Icc 2 D).filter Nat.Prime
  let a := fun p : ℕ => if p ≤ Z then N else s
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset a id P
    (fun _ hp => (mem_filter.mp hp).2.ne_zero)
    (fun _ hp _ hq e => (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr e)
  let M := (K+N+D+1).factorial
  let n := x + M
  have hm : K+N+D+1 ≤ M := Nat.self_le_factorial _
  have big : K+N+D < n := by unfold n; omega
  have hit : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ n-a p := by
    intro p hp le
    have t : x ≡ a p [MOD p] := hx p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,le⟩,hp⟩)
    have d : p ∣ M := Nat.dvd_factorial hp.pos (by omega)
    have u : n ≡ a p [MOD p] := by simpa [n] using t.add d.modEq_zero_nat
    exact u.symm.dvd'
  have old : ∀ p : ℕ, p.Prime → p ≤ Z → p ∣ n-N := by
    intro p hp le
    simpa [a,le] using hit p hp (by omega)
  have pat := prime_pattern_add zN old
  rw [show N+(n-N) = n by omega] at pat
  have sub : holes n s D ⊆ holes N s Z := by
    intro p hp
    obtain ⟨pr,le,miss⟩ := mem_holes.mp hp
    have l : p ≤ Z := by
      by_contra bad
      exact miss (by simpa [a,bad] using hit p pr le)
    exact mem_holes.mpr ⟨pr,l,fun d => miss ((pat p s pr l sz).mp d)⟩
  have early : holes n s Y ⊆ holes n s D := by
    intro p hp
    obtain ⟨pr,le,miss⟩ := mem_holes.mp hp
    exact mem_holes.mpr ⟨pr,by omega,miss⟩
  refine ⟨n,D,by omega,zd,by omega,old,?_⟩
  intro A' G
  have eq := greedy_offsets_of_pattern zN (by omega : Z < n) seed G pat
  have cap := card_le_card sub
  have gainY := h n (by omega) A' G (fun t => r ((eq s hs sz).mpr t))
    ((card_le_card early).trans cap)
  exact ⟨eq,gainY.trans_le (gain_mono yd),
    (rough_cap n s D).trans (pow_le_pow_right₀ (by norm_num) cap)⟩

end Erdos460.CumulativeEscape
#print axioms Erdos460.CumulativeEscape.acquire
#print axioms Erdos460.CumulativeEscape.bill
#print axioms Erdos460.CumulativeEscape.next_hole
#print axioms Erdos460.CumulativeEscape.cumulative
#print axioms Erdos460.CumulativeEscape.smooth_bill
#print axioms Erdos460.CumulativeEscape.rough_cap
#print axioms Erdos460.CumulativeEscape.simultaneous
#print axioms Erdos460.CumulativeEscape.extend
