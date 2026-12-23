import ProblemSpec

/-! A same-endpoint estimate for all prime collisions, including ones
whose marks are rejected. No distribution theorem is used. -/

open Finset
namespace Erdos460.HeightSpine
open ProblemSpec
open scoped Classical

noncomputable def scale (n : ℕ) : ℝ := 1 + Real.log n

private theorem scale_pos (n : ℕ) : 0 < scale n :=
  add_pos_of_pos_of_nonneg one_pos (Real.log_natCast_nonneg n)

private theorem log_budget {M n : ℕ} (hm : 0 < M) (hle : M ≤ n) :
    (∑ p ∈ M.primeFactors, Real.log p) ≤ Real.log n := by
  have hp : ∀ p ∈ M.primeFactors, 0 < p :=
    fun p h => (Nat.prime_of_mem_primeFactors h).pos
  have he : (∏ p ∈ M.primeFactors, p) ≤ n :=
    (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd M)).trans hle
  rw [← Real.log_prod (s := M.primeFactors) (f := fun p : ℕ => (p : ℝ)) (fun p h => (by exact_mod_cast (hp p h).ne' : (p:ℝ) ≠ 0))]
  apply Real.log_le_log
  · exact prod_pos fun p h => by exact_mod_cast hp p h
  · rw [← Nat.cast_prod]; exact_mod_cast he

/-- A multiplier may be chosen separately at every gap. -/
noncomputable def bill (n : ℕ) (v : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors.filter (fun p => p ≤ n-m),
    v (n-m-p) * Real.log p

theorem total_bill (n : ℕ) (v : ℕ → ℝ) (hv : ∀ g, 0 ≤ v g) :
    (∑ m ∈ Ico 1 n, bill n v m) ≤ (∑ g ∈ range n, v g) * Real.log n := by
  let P (m : ℕ) := m.primeFactors.filter fun p => p ≤ n-m
  let S := (Ico 1 n).sigma P
  let gap (x : (_ : ℕ) × ℕ) := n-x.1-x.2
  have facts (x : (_ : ℕ) × ℕ) (hx : x ∈ S) :
      1 ≤ x.1 ∧ x.1 < n ∧ Nat.Prime x.2 ∧ x.2 ∣ x.1 ∧ x.2 ≤ n-x.1 := by
    obtain ⟨hi,hp⟩ := mem_sigma.mp hx
    obtain ⟨hs,hl⟩ := mem_filter.mp hp
    exact ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2,Nat.prime_of_mem_primeFactors hs,
      Nat.dvd_of_mem_primeFactors hs,hl⟩
  have maps (x) (hx : x ∈ S) : gap x ∈ range n := by
    have := facts x hx
    apply mem_range.mpr
    unfold gap
    omega
  have eq : (∑ m ∈ Ico 1 n, bill n v m) =
      ∑ x ∈ S, v (gap x) * Real.log x.2 := by
    rw [sum_sigma]
    rfl
  rw [eq,← sum_fiberwise_of_maps_to maps (fun x => v (gap x) * Real.log x.2),sum_mul]
  apply sum_le_sum
  intro g hg
  have hn := mem_range.mp hg
  let T := S.filter fun x => gap x = g
  have decode (x) (hx : x ∈ T) : x.1 + x.2 = n-g ∧ x.2 ∈ (n-g).primeFactors := by
    obtain ⟨hs,h⟩ := mem_filter.mp hx
    obtain ⟨_,_,hp,hd,hl⟩ := facts x hs
    unfold gap at h
    have he : x.1 + x.2 = n-g := by omega
    refine ⟨he,Nat.mem_primeFactors.mpr ⟨hp,?_,by omega⟩⟩
    rw [← he]
    exact dvd_add hd (dvd_refl _)
  have inj : Set.InjOn (fun x : (_ : ℕ) × ℕ => x.2) (T : Set ((_ : ℕ) × ℕ)) := by
    rintro ⟨m,p⟩ hm ⟨b,q⟩ hb e
    change p=q at e
    have h₁ : m+p=n-g := (decode _ hm).1
    have h₂ : b+q=n-g := (decode _ hb).1
    have : m=b := by omega
    subst b q
    rfl
  have sub : T.image (fun x => x.2) ⊆ (n-g).primeFactors := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact (decode x hx).2
  calc
    _ = v g * ∑ p ∈ (T.image (fun x => (x.2 : ℕ)) : Finset ℕ), Real.log (p : ℝ) := by
      rw [sum_image inj,mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => Real.log_natCast_nonneg p)).trans
        (log_budget (by omega) (Nat.sub_le _ _))) (hv g)

noncomputable def rate (n g : ℕ) : ℝ := (1 / ((g:ℝ)+1)) / scale n ^ 2

theorem unit_bill (n : ℕ) : (∑ m ∈ Ico 1 n, bill n (rate n) m) ≤ 1 := by
  have h := scale_pos n
  have hl := Real.log_natCast_nonneg n
  have hh : (∑ g ∈ range n, (1:ℝ) / ((g:ℝ)+1)) ≤ scale n := by
    simpa only [scale,harmonic,Rat.cast_add,Rat.cast_one,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      Nat.cast_add,Nat.cast_one,one_div] using harmonic_le_one_add_log n
  refine (total_bill n (rate n) (fun g => by unfold rate; positivity)).trans ?_
  unfold rate
  rw [← sum_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,sq]
  exact mul_le_mul hh (by unfold scale; linarith) hl h.le

def Eligible (n m p : ℕ) : Prop :=
  p.Prime ∧ p ∣ m ∧ p ≤ n-m

def Cheap (n m p : ℕ) : Prop :=
  1 / ((n-m : ℕ) : ℝ) ≤ rate n (n-m-p) * Real.log p

/-- Even one sufficiently close expiry pays for the whole row.
No requirement that the prime is the least factor or actually used. -/
theorem cheap_le_one {n : ℕ} (T : Finset ℕ) (ht : T ⊆ Ico 1 n)
    (h : ∀ m ∈ T, ∃ p, Eligible n m p ∧ Cheap n m p) : weight n T ≤ 1 := by
  have nn (m p : ℕ) : 0 ≤ rate n (n-m-p) * Real.log p := by
    have := Real.log_natCast_nonneg p
    unfold rate
    positivity
  apply le_trans _ (unit_bill n)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := bill n (rate n)) ht
    (fun m _ _ => sum_nonneg (fun p _ => nn m p)))
  apply sum_le_sum
  intro m hm
  obtain ⟨p,⟨hp,hd,hl⟩,hc⟩ := h m hm
  have hm0 := (mem_Ico.mp (ht hm)).1
  exact hc.trans (single_le_sum (f := fun q => rate n (n-m-q) * Real.log q)
    (fun q _ => nn m q) (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,hl⟩))

/-- Use an earlier age separately for each mark. -/
def Window (n d u : ℕ) : Prop :=
  0 < u ∧ u ≤ d ∧ ((d-u : ℕ) : ℝ) * scale n ^ 2 ≤ u * Real.log u

theorem window_pays {n m u p : ℕ} (hw : Window n (n-m) u)
    (he : Eligible n m p) (hl : u < p) : Cheap n m p := by
  obtain ⟨hu,hud,h⟩ := hw
  have hp := he.2.2
  have h0 := scale_pos n
  have hd : 0 < n-m := by omega
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hgap : ((n-m-p : ℕ):ℝ) + 1 ≤ ((n-m-u : ℕ) : ℝ) := by
    exact_mod_cast (show n-m-p+1 ≤ n-m-u by omega)
  have hh : (((n-m-p : ℕ):ℝ) + 1) * scale n ^ 2 ≤ ((n-m:ℕ):ℝ) * Real.log p :=
    (mul_le_mul_of_nonneg_right hgap (sq_nonneg _)).trans (h.trans
      (mul_le_mul (by exact_mod_cast hud)
        (Real.log_le_log hu' (by exact_mod_cast hl.le)) (Real.log_natCast_nonneg _) (by positivity)))
  unfold Cheap rate
  rw [div_div,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (Real.log _)]
  exact hh

/-- An active prime may mean any factor, or only one shared with
an earlier selected mark. The cutoff is applied to its size. -/
noncomputable def relaxed (n : ℕ) (active : ℕ → ℕ → Prop) : Finset ℕ :=
  (Ico 1 n).filter fun m => ∃ u, Window n (n-m) u ∧
    ∀ p, Eligible n m p → active m p → u < p

def Exact (n : ℕ) (active : ℕ → ℕ → Prop) (A : Finset ℕ) : Prop :=
  ∀ m, m ∈ A ↔ m ∈ Ico 1 n ∧ ∀ p, Eligible n m p → ¬ active m p

theorem sandwich {n : ℕ} {active : ℕ → ℕ → Prop} {A : Finset ℕ}
    (ha : Exact n active A) :
    weight n A ≤ weight n (relaxed n active) ∧
    weight n (relaxed n active) ≤ weight n A + 1 := by
  have sub : A ⊆ relaxed n active := by
    intro m hm
    obtain ⟨hi,hs⟩ := (ha m).mp hm
    have hl := (mem_Ico.mp hi).2
    refine mem_filter.mpr ⟨hi,n-m,⟨by omega,le_rfl,?_⟩,fun p he h => (hs p he h).elim⟩
    simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) (n-m)) (Real.log_natCast_nonneg (n-m))
  refine ⟨sum_le_sum_of_subset_of_nonneg sub (by intros; positivity),?_⟩
  have loss : weight n (relaxed n active \ A) ≤ 1 := by
    apply cheap_le_one _ (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1)
    intro m hm
    obtain ⟨hr,hno⟩ := mem_sdiff.mp hm
    obtain ⟨hi,u,hw,hu⟩ := mem_filter.mp hr
    have ex : ∃ p, Eligible n m p ∧ active m p := by
      by_contra! bad
      exact hno ((ha m).mpr ⟨hi,bad⟩)
    obtain ⟨p,he,hact⟩ := ex
    exact ⟨p,he,window_pays hw he (hu p he hact)⟩
  have eq : weight n (relaxed n active \ A) + weight n A = weight n (relaxed n active) :=
    sum_sdiff sub
  linarith

def owned (b : Bool) (n : ℕ) (A : Finset ℕ) (m p : ℕ) : Prop :=
  (b = true ∧ p ∣ n) ∨ ∃ t ∈ A, m < t ∧ p ∣ t

theorem greedy_exact {b : Bool} {n : ℕ} {A : Finset ℕ} (h : Greedy b n A) :
    Exact n (owned b n A) A := by
  intro m
  rw [greedy_mem_iff h]
  constructor
  · rintro ⟨hi,hz,he⟩
    refine ⟨hi,?_⟩
    rintro p ⟨hp,hd,_⟩ (⟨hb,hn⟩|⟨t,ht,hm,hp'⟩)
    · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd hn (hz hb)
    · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd hp' (he t ht hm)
  · rintro ⟨hi,hs⟩
    have hm := (mem_Ico.mp hi).2
    refine ⟨hi,?_,?_⟩
    · intro hb
      by_contra hc
      obtain ⟨p,hp,hd,hn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact hs p ⟨hp,hd,Nat.le_of_dvd (by omega) (Nat.dvd_sub hn hd)⟩ (.inl ⟨hb,hn⟩)
    · intro t ht hmt
      by_contra hc
      obtain ⟨p,hp,hd,hp'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have := (mem_Ico.mp (h.1.1 ht)).2
      have hl := Nat.le_of_dvd (show 0 < t-m by omega) (Nat.dvd_sub hp' hd)
      exact hs p ⟨hp,hd,by omega⟩ (.inr ⟨t,ht,hmt,hp'⟩)

theorem rough_exact (n : ℕ) : Exact n (fun _ _ => True) (roughSet n) := by
  intro m
  rw [roughSet,mem_filter]
  constructor
  · rintro ⟨hi,hr⟩
    refine ⟨hi,?_⟩
    rintro p ⟨hp,hd,hl⟩ _
    rcases hr with e|e
    · exact hp.not_dvd_one (e ▸ hd)
    · exact (not_lt_of_ge hl) (e p hp hd)
  · rintro ⟨hi,h⟩
    exact ⟨hi,Or.inr fun p hp hd => lt_of_not_ge fun hl => h p ⟨hp,hd,hl⟩ trivial⟩

/-- The arithmetic window test has no choices of greedy scans. -/
noncomputable def pool (n : ℕ) : Finset ℕ :=
  (Ico 1 n).filter fun m => ∃ u, Window n (n-m) u ∧ Rough m u

theorem pool_eq (n : ℕ) : pool n = relaxed n (fun _ _ => True) := by
  ext m
  rw [pool,relaxed,mem_filter,mem_filter]
  constructor
  · rintro ⟨hi,u,hw,hr⟩
    refine ⟨hi,u,hw,?_⟩
    rintro p ⟨hp,hd,_⟩ _
    rcases hr with e|e
    · exact (hp.not_dvd_one (e ▸ hd)).elim
    · exact e p hp hd
  · rintro ⟨hi,u,hw,h⟩
    refine ⟨hi,u,hw,Or.inr ?_⟩
    intro p hp hd
    by_cases hl : p ≤ n-m
    · exact h p ⟨hp,hd,hl⟩ trivial
    · exact hw.2.1.trans_lt (lt_of_not_ge hl)

theorem pool_bound (n : ℕ) :
    forcedWeight n ≤ weight n (pool n) ∧ weight n (pool n) ≤ forcedWeight n + 1 := by
  rw [pool_eq]
  exact sandwich (rough_exact n)

/-- The sole unproved lower bound in the arithmetic route. -/
def Supply : Prop := ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, C < weight n (pool n)

theorem rough_iff (b : Bool) : RoughDiverges b ↔ Supply := by
  constructor
  · intro h C
    obtain ⟨K,hK⟩ := h C
    refine ⟨K,?_⟩
    intro n hn
    obtain ⟨A,hA⟩ := greedy_exists b n
    exact (hK n hn A hA).trans_le (pool_bound n).1
  · intro h C
    obtain ⟨K,hK⟩ := h (C+1)
    refine ⟨K,?_⟩
    intro n hn A hA
    exact lt_of_add_lt_add_right ((hK n hn).trans_le (pool_bound n).2)

theorem full_iff (b : Bool) : FullDiverges b ↔
    Diverges b (fun n A => weight n (relaxed n (owned b n A))) := by
  constructor
  · intro h C
    obtain ⟨K,hK⟩ := h C
    exact ⟨K,fun n hn A hA => (hK n hn A hA).trans_le (sandwich (greedy_exact hA)).1⟩
  · intro h C
    obtain ⟨K,hK⟩ := h (C+1)
    exact ⟨K,fun n hn A hA => lt_of_add_lt_add_right
      ((hK n hn A hA).trans_le (sandwich (greedy_exact hA)).2)⟩

theorem both (supply : Supply) (b : Bool) : RoughDiverges b ∧ FullDiverges b := by
  have h := (rough_iff b).mpr supply
  exact ⟨h,full_yes_of_rough_yes b h⟩

/-- Ages can be omitted. The cost of omissions is measured in harmonic weight. -/
noncomputable def H (U : Finset ℕ) : ℝ := ∑ u ∈ U, (1:ℝ)/u

structure Sample (n : ℕ) (U : Finset ℕ) (f : ℕ → ℕ) : Prop where
  valid : ∀ u ∈ U, f u ∈ Ico 1 n
  age : ∀ u ∈ U, Window n (n-f u) u
  distinct : Set.InjOn f (U : Set ℕ)

noncomputable def observed (U : Finset ℕ) (f : ℕ → ℕ) : ℝ :=
  H (U.filter fun u => Rough (f u) u)

private theorem price {n d u : ℕ} (hd : d ≤ n) (hw : Window n d u) :
    (1:ℝ)/u ≤ 1/(d:ℝ) + (1/u)/scale n := by
  obtain ⟨hu,hud,h⟩ := hw
  have hL := scale_pos n
  have hd0 : 0 < d := by omega
  have hle : Real.log u ≤ scale n :=
    (Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast hud.trans hd)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hs : ((d:ℝ) - u) * scale n ≤ d := by
    apply le_of_mul_le_mul_right _ hL
    rw [mul_assoc,← sq,← Nat.cast_sub hud]
    exact h.trans (mul_le_mul (by exact_mod_cast hud) hle (Real.log_natCast_nonneg _)
      (by positivity))
  field_simp
  linarith

private theorem harmonic_cap {n : ℕ} {U : Finset ℕ} (sub : U ⊆ Icc 1 n) :
    H U ≤ scale n := by
  have h : H (Icc 1 n) ≤ scale n := by
    simpa only [H,scale,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      one_div] using harmonic_le_one_add_log n
  exact le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)) h

private theorem Sample.bound {n : ℕ} {U : Finset ℕ} {f : ℕ → ℕ}
    (s : Sample n U f) {V B : Finset ℕ} (hv : V ⊆ U) (hb : ∀ u ∈ V, f u ∈ B) :
    H V ≤ weight n B + 1 := by
  have sub : V ⊆ Icc 1 n := by
    intro u hu
    have h := s.age u (hv hu)
    exact mem_Icc.mpr ⟨h.1,h.2.1.trans (Nat.sub_le _ _)⟩
  have inc : V.image f ⊆ B := by
    intro m hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    exact hb u hu
  calc
    _ ≤ ∑ u ∈ V, ((1:ℝ)/((n-f u:ℕ):ℝ) + (1/u)/scale n) :=
      sum_le_sum fun u hu => price (Nat.sub_le _ _) (s.age u (hv hu))
    _ = weight n (V.image f) + H V / scale n := by
      have inj : Set.InjOn f (V : Set ℕ) := fun _ h _ k => s.distinct (hv h) (hv k)
      rw [sum_add_distrib,weight,sum_image inj,H,sum_div]
    _ ≤ _ := add_le_add (sum_le_sum_of_subset_of_nonneg inc (by intros; positivity))
      ((div_le_one (scale_pos n)).mpr (harmonic_cap sub))

/-- Upper and lower bounds for the very same assignment of times.
Only the lower bound needs coverage of most ages. -/
theorem sample_bounds {n : ℕ} {U : Finset ℕ} {f : ℕ → ℕ} (s : Sample n U f) :
    observed U f ≤ forcedWeight n + 2 ∧
      forcedWeight n ≤ observed U f + 1 + (weight n (Ico 1 n) - H U) := by
  constructor
  · have h : observed U f ≤ weight n (pool n) + 1 := by
      refine s.bound (filter_subset _ _) ?_
      intro u hu
      obtain ⟨hi,hr⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨s.valid u hi,u,s.age u hi,hr⟩
    linarith [(pool_bound n).2]
  · let V := U.filter fun u => ¬ Rough (f u) u
    have h : H V ≤ weight n (Ico 1 n \ roughSet n) + 1 := by
      refine s.bound (filter_subset _ _) ?_
      intro u hu
      obtain ⟨hi,hr⟩ := mem_filter.mp hu
      refine mem_sdiff.mpr ⟨s.valid u hi,fun hmem => hr ?_⟩
      have hrough : Rough (f u) (n-f u) := (mem_filter.mp hmem).2
      exact hrough.imp_right fun hp p hpr hd => (s.age u hi).2.1.trans_lt (hp p hpr hd)
    have eq : observed U f + H V = H U :=
      sum_filter_add_sum_filter_not U (fun u => Rough (f u) u) (fun u => (1:ℝ)/u)
    have sub : roughSet n ⊆ Ico 1 n := filter_subset _ _
    have split : weight n (Ico 1 n \ roughSet n) + forcedWeight n = weight n (Ico 1 n) :=
      sum_sdiff sub
    linarith

def ages (n : ℕ) := (Ico 1 n).filter fun u => 2*u < n

private theorem omitted (n : ℕ) : weight n (Ico 1 n) - H (ages n) ≤ 2 := by
  by_cases hn : n = 0
  · subst n
    simp [weight,H,ages]
  have eq : weight n (Ico 1 n) = H (Ico 1 n) := by
    unfold weight H
    refine sum_bij (fun m _ => n-m) ?_ ?_ ?_ ?_
    · intro m hm
      have := mem_Ico.mp hm
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · intro a ha b hb he
      have := mem_Ico.mp ha
      have := mem_Ico.mp hb
      omega
    · intro u hu
      have := mem_Ico.mp hu
      exact ⟨n-u,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intros; rfl
  let T := (Ico 1 n).filter fun u => ¬ 2*u < n
  have hs : H (ages n) + H T = H (Ico 1 n) :=
    sum_filter_add_sum_filter_not _ (fun u => 2*u < n) _
  have h : H T ≤ 2 := by
    calc
      _ ≤ ∑ _u ∈ T, (2:ℝ)/n := by
        apply sum_le_sum
        intro u hu
        obtain ⟨hi,hl⟩ := mem_filter.mp hu
        have hp := (mem_Ico.mp hi).1
        have h0 : 0 < u := hp
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact_mod_cast le_of_not_gt hl
      _ ≤ ∑ _u ∈ range n, (2:ℝ)/n := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
        exact fun u hu => mem_range.mpr (mem_Ico.mp (mem_filter.mp hu).1).2
      _ = 2 := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp
  linarith

def Schedule (n : ℕ) (h : ℕ → ℕ) : Prop :=
  Monotone h ∧ ∀ u ∈ ages n, h u ≤ u ∧ (h u : ℝ) * scale n ^ 2 ≤ u * Real.log u

noncomputable def scanWeight (n : ℕ) (h : ℕ → ℕ) : ℝ :=
  observed (ages n) (fun u => n-(u+h u))

theorem schedule_bounds {n : ℕ} {h : ℕ → ℕ} (hs : Schedule n h) :
    scanWeight n h ≤ forcedWeight n + 2 ∧ forcedWeight n ≤ scanWeight n h + 3 := by
  have valid (u : ℕ) (hu : u ∈ ages n) : 0 < u ∧ u + h u < n := by
    obtain ⟨i,j⟩ := mem_filter.mp hu
    have := mem_Ico.mp i
    have := (hs.2 u hu).1
    omega
  have s : Sample n (ages n) (fun u => n-(u+h u)) := by
    constructor
    · intro u hu
      have := valid u hu
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · intro u hu
      obtain ⟨hp,hl⟩ := valid u hu
      rw [Nat.sub_sub_self hl.le]
      refine ⟨hp,by omega,?_⟩
      rw [Nat.add_sub_cancel_left]
      exact (hs.2 u hu).2
    · intro u hu v hv he
      change n-(u+h u)=n-(v+h v) at he
      have := valid u hu
      have := valid v hv
      rcases le_total u v with e|e
      · have := hs.1 e; omega
      · have := hs.1 e; omega
  unfold scanWeight
  exact ⟨(sample_bounds s).1,by linarith [(sample_bounds s).2,omitted n]⟩

/-- The displacement can be fixed in advance for each endpoint.
There is no existential donor selection or averaging over endpoints. -/
theorem schedule_iff (b : Bool) (h : ℕ → ℕ → ℕ) (hs : ∀ n, Schedule n (h n)) :
    RoughDiverges b ↔ ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, C < scanWeight n (h n) := by
  constructor
  · intro hd C
    obtain ⟨N,hN⟩ := hd (C+3)
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨A,hA⟩ := greedy_exists b n
    exact lt_of_add_lt_add_right ((hN n hn A hA).trans_le (schedule_bounds (hs n)).2)
  · intro hd C
    obtain ⟨N,hN⟩ := hd (C+2)
    exact ⟨N,fun n hn _ _ => lt_of_add_lt_add_right
      ((hN n hn).trans_le (schedule_bounds (hs n)).1)⟩

end Erdos460.HeightSpine
#print axioms Erdos460.HeightSpine.sample_bounds
#print axioms Erdos460.HeightSpine.schedule_bounds
#print axioms Erdos460.HeightSpine.schedule_iff
#print axioms Erdos460.HeightSpine.total_bill
#print axioms Erdos460.HeightSpine.unit_bill
#print axioms Erdos460.HeightSpine.cheap_le_one
#print axioms Erdos460.HeightSpine.window_pays
#print axioms Erdos460.HeightSpine.sandwich
#print axioms Erdos460.HeightSpine.pool_bound
#print axioms Erdos460.HeightSpine.rough_iff
#print axioms Erdos460.HeightSpine.full_iff
#print axioms Erdos460.HeightSpine.both
