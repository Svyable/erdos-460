import EarliestHistory

namespace Erdos460.ExactQuestions
open Erdos460.Acquisition Erdos460.CausalPeeling

/-- Independent strict unanchored recursion. The zero offset is absent. -/
def Unanchored (n : Nat) (T : Nat → Prop) : Prop :=
  ∀ d, T d ↔ 0<d ∧ d<n ∧
    ∀ a, a<d → T a → Nat.Coprime (n-d) (n-a)

def unselected (n d : Nat) : Prop :=
  0<d ∧ d<n ∧ ∀ a, (ha : a<d) → unselected n a →
    Nat.Coprime (n-d) (n-a)
termination_by d

theorem unselected_rule (n : Nat) : Unanchored n (unselected n) := by
  intro d
  rw [unselected]

theorem unanchored_unique {n : Nat} {S T : Nat → Prop}
    (hs : Unanchored n S) (ht : Unanchored n T) : S=T := by
  funext d
  apply propext
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rw [hs d,ht d]
    constructor
    · rintro ⟨h0,hd,h⟩
      exact ⟨h0,hd,fun a ha ht => h a ha ((ih a ha).mpr ht)⟩
    · rintro ⟨h0,hd,h⟩
      exact ⟨h0,hd,fun a ha hs => h a ha ((ih a ha).mp hs)⟩

def shift (S : Nat → Prop) (d : Nat) : Prop := 0<d ∧ S (d-1)

/-- No relabeling of proper versus rough terms is asserted. -/
theorem shift_rule {n : Nat} {S : Nat → Prop} (h : Greedy n S) :
    Unanchored (n+1) (shift S) := by
  intro d
  constructor
  · rintro ⟨hd,hs⟩
    have hb := (h (d-1)).mp hs
    refine ⟨hd,by omega,?_⟩
    intro a ha hsa
    have hc := hb.2 (a-1) (by have := hsa.1; omega) hsa.2
    rwa [show n-(d-1)=n+1-d by omega,
      show n-(a-1)=n+1-a by have := hsa.1; omega] at hc
  · rintro ⟨hd,hdn,hp⟩
    refine ⟨hd,(h (d-1)).mpr ⟨by omega,?_⟩⟩
    intro a ha hsa
    have ht : shift S (a+1) := ⟨by omega,by simpa using hsa⟩
    have hc := hp (a+1) (by omega) ht
    rwa [show n+1-d=n-(d-1) by omega,
      show n+1-(a+1)=n-a by omega] at hc

theorem canonical_shift (n d : Nat) :
    unselected (n+1) (d+1) ↔ selected n d := by
  have he := unanchored_unique (unselected_rule (n+1))
    (shift_rule (selected_greedy n))
  rw [he]
  simp [shift]

noncomputable def S (n : Nat) : Rat := greedyCost n (selected n)
noncomputable def U (n : Nat) : Rat := greedyCost n (unselected n)

theorem shifted_support {n : Nat} {A : Nat → Prop}
    (hg : Greedy n A) (hn : 0<n) :
    greedySupport (n+1) (shift A) = 1 :: (greedySupport n A).map Nat.succ := by
  classical
  unfold greedySupport
  rw [List.range_succ_eq_map]
  simp only [List.filter_cons,decide_eq_true_eq, Nat.lt_irrefl, false_and,
    ite_false,List.filter_map]
  have he : (List.range n).filter (fun a => decide (A a)) =
      0 :: (List.range n).filter (fun a => decide (0<a ∧ A a)) := by
    cases n with
    | zero => omega
    | succ n =>
      rw [List.range_succ_eq_map]
      have hz := greedy_zero hg hn
      simp [hz,List.filter_map,Function.comp_def]
  have hfilter : (List.range n).filter
      ((fun d => decide (0<d ∧ shift A d)) ∘ Nat.succ) =
        (List.range n).filter (fun a => decide (A a)) := by
    apply List.filter_congr
    intro a _
    simp [shift]
  rw [hfilter,he,List.map_cons]

theorem recip_divInt (d : Nat) : recip d = Rat.divInt 1 (Int.ofNat d) := by
  rw [Rat.divInt_eq_div]
  rfl

theorem recip_one : recip 1 = 1 := by
  rw [recip_divInt]
  exact Rat.divInt_self' (by decide : (1:Int)≠0)

theorem recip_step_bounds (d : Nat) (hd : 0<d) :
    recip (d+1) ≤ recip d ∧ recip d ≤ recip (d+1)+recip (d+1) := by
  have hd0 : (d:Int)≠0 := Int.natCast_ne_zero.mpr (by omega)
  have hs0 : ((d+1:Nat):Int)≠0 := Int.natCast_ne_zero.mpr (by omega)
  constructor
  · apply (Rat.le_iff_sub_nonneg ..).mpr
    rw [recip_divInt,recip_divInt]
    change 0≤Rat.divInt 1 (d:Int)-Rat.divInt 1 ((d+1:Nat):Int)
    rw [Rat.divInt_sub_divInt 1 1 hd0 hs0]
    apply Rat.divInt_nonneg
    · simp only [Int.natCast_add,Int.natCast_one,Int.one_mul]
      omega
    · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · apply (Rat.le_iff_sub_nonneg ..).mpr
    rw [recip_divInt,recip_divInt]
    change 0≤Rat.divInt 1 ((d+1:Nat):Int)+Rat.divInt 1 ((d+1:Nat):Int)-Rat.divInt 1 (d:Int)
    rw [Rat.divInt_add_divInt 1 1 hs0 hs0]
    rw [Rat.divInt_sub_divInt _ 1 (Int.mul_ne_zero hs0 hs0) hd0]
    apply Rat.divInt_nonneg
    · have hc : (1:Int)≤d := by omega
      have hmul := Int.mul_nonneg (by omega : 0≤(d:Int)-1)
        (by omega : 0≤(d:Int)+1)
      simp only [Int.natCast_add,Int.natCast_one,Int.one_mul]
      simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.one_mul,Int.mul_one] at hmul ⊢
      omega
    · exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        (Int.natCast_nonneg _)

theorem add_le_add {a b c d : Rat} (h : a≤b) (h' : c≤d) :
    a+c≤b+d := Rat.le_trans (Rat.add_le_add_right.mpr h)
      (Rat.add_le_add_left.mpr h')

theorem harmonic_nonneg (xs : List Nat) : 0≤harmonic xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons d ds ih =>
    change 0≤recip d+harmonic ds
    have h := add_le_add (recip_nonneg d) ih
    rwa [Rat.zero_add] at h

theorem harmonic_shift_bounds (xs : List Nat) (hp : ∀ d∈xs,0<d) :
    harmonic (xs.map Nat.succ) ≤ harmonic xs ∧
    harmonic xs ≤ harmonic (xs.map Nat.succ)+harmonic (xs.map Nat.succ) := by
  induction xs with
  | nil => exact ⟨Rat.le_refl,by change (0:Rat)≤0+0; rw [Rat.zero_add]; exact Rat.le_refl⟩
  | cons d ds ih =>
    obtain ⟨h1,h2⟩ := ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    obtain ⟨hd1,hd2⟩ := recip_step_bounds d (hp d (by simp))
    constructor
    · change recip (d+1)+harmonic (ds.map Nat.succ) ≤ recip d+harmonic ds
      exact add_le_add hd1 h1
    · change recip d+harmonic ds ≤
        (recip (d+1)+harmonic (ds.map Nat.succ))+
        (recip (d+1)+harmonic (ds.map Nat.succ))
      have he := add_le_add hd2 h2
      simpa only [Rat.add_assoc,Rat.add_comm,Rat.add_left_comm] using he

theorem shift_weight_exact {n : Nat} (hn : 0<n) :
    U (n+1) = 1+harmonic ((greedySupport n (selected n)).map Nat.succ) := by
  unfold U
  have he := unanchored_unique (unselected_rule (n+1))
    (shift_rule (selected_greedy n))
  rw [he]
  unfold greedyCost
  rw [shifted_support (selected_greedy n) hn]
  change recip 1+_ = _
  rw [recip_one]
  rfl

theorem shift_weight_bounds {n : Nat} (hn : 0<n) :
    S n ≤ U (n+1)+U (n+1) ∧ U (n+1) ≤ S n+1 := by
  classical
  have hp : ∀ d∈greedySupport n (selected n),0<d := by
    intro d hd
    unfold greedySupport at hd
    exact (of_decide_eq_true (List.mem_filter.mp hd).2).1
  obtain ⟨hl,hu⟩ := harmonic_shift_bounds _ hp
  rw [shift_weight_exact hn]
  change harmonic (greedySupport n (selected n)) ≤ _ ∧ _ ≤
    harmonic (greedySupport n (selected n))+1
  constructor
  · apply Rat.le_trans hu
    have hh : harmonic ((greedySupport n (selected n)).map Nat.succ) ≤
        1+harmonic ((greedySupport n (selected n)).map Nat.succ) := by
      have he : (0:Rat)≤1 := by decide
      have hh := (Rat.add_le_add_right (c:=harmonic ((greedySupport n (selected n)).map Nat.succ))).mpr he
      rwa [Rat.zero_add] at hh
    exact add_le_add hh hh
  · rw [Rat.add_comm 1]
    exact Rat.add_le_add_right.mpr hl

def asRat (C : Nat) : Rat := Rat.ofInt (Int.ofNat C)

def Diverges (f : Nat → Rat) : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N≤n → asRat C≤f n

def Bounded (f : Nat → Rat) : Prop :=
  ∃ C : Nat, ∀ N : Nat, ∃ n, N≤n ∧ ¬asRat C≤f n

theorem asRat_add (a b : Nat) : asRat (a+b)=asRat a+asRat b :=
  Rat.natCast_add a b

theorem shift_divergence : Diverges S ↔ Diverges U := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h (C+C)
    refine ⟨max N 1+1,?_⟩
    intro n hn
    have hs := hN (n-1) (by omega)
    have hb := (shift_weight_bounds (n:=n-1) (by omega)).1
    rw [show n-1+1=n by omega] at hb
    have hh := Rat.le_trans hs hb
    rw [asRat_add] at hh
    by_cases hle : asRat C≤U n
    · exact hle
    · have hUC : U n≤asRat C := (Rat.le_total ..).resolve_left hle
      have h1 := (Rat.add_le_add_left (c:=asRat C)).mpr hUC
      exact Rat.add_le_add_right.mp (Rat.le_trans h1 hh)
  · intro h C
    obtain ⟨N,hN⟩ := h (C+1)
    refine ⟨max N 1,?_⟩
    intro n hn
    have hh := Rat.le_trans (hN (n+1) (by omega)) (shift_weight_bounds (by omega : 0<n)).2
    rw [asRat_add] at hh
    exact Rat.add_le_add_right.mp hh

theorem canonical_divergence : Diverges S ↔ TranslatedDivergence := by
  rw [translated_divergence_iff,←divergence_iff]
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,?_⟩
    intro n hn T ht
    have he := greedy_unique ht (selected_greedy n)
    rw [he]
    exact hN n hn
  · intro h C
    obtain ⟨N,hN⟩ := h C
    exact ⟨N,fun n hn => hN n hn _ (selected_greedy n)⟩

theorem bounded_iff_not {f : Nat → Rat} : Bounded f ↔ ¬Diverges f := by
  classical
  constructor
  · rintro ⟨C,hC⟩ h
    obtain ⟨N,hN⟩ := h C
    obtain ⟨n,hn,hbad⟩ := hC N
    exact hbad (hN n hn)
  · intro h
    by_cases he : Bounded f
    · exact he
    · exfalso
      apply h
      intro C
      by_cases hC : ∃ N, ∀ n, N≤n → asRat C≤f n
      · exact hC
      · exact False.elim (he ⟨C,fun N => by
          by_cases hbad : ∃ n, N≤n ∧ ¬asRat C≤f n
          · exact hbad
          · exact False.elim (hC ⟨N,fun n hn => by
              by_cases hh : asRat C≤f n
              · exact hh
              · exact False.elim (hbad ⟨n,hn,hh⟩)⟩)⟩)

theorem shift_bounded : Bounded S ↔ Bounded U := by
  rw [bounded_iff_not,bounded_iff_not,shift_divergence]

/-- Exact strict forced middle sum. Unit marks satisfy the prime test
vacuously; no cutoff equality is included. -/
def roughAt (n d : Nat) : Prop :=
  ∀ p, Prime p → p∣n-d → d<p

noncomputable def T (n : Nat) : Rat :=
  open Classical in
  harmonic ((List.range n).filter fun d =>
    decide (0<d ∧ d*d<n ∧ roughAt n d))

theorem T_le_S (n : Nat) : T n≤S n := by
  classical
  unfold T S greedyCost greedySupport
  apply harmonic_filter_le
  intro d h
  obtain ⟨hd,hsq,hr⟩ := of_decide_eq_true h
  have hdn : d<n := by
    have hmul := Nat.mul_le_mul_left d (by omega : 1≤d)
    omega
  have hl := rough_in_first hd hdn hr
  exact decide_eq_true ((bracket (selected_greedy n) 1).1 d hl)

theorem forced_sufficient (h : Diverges T) : Diverges S := by
  intro C
  obtain ⟨N,hN⟩ := h C
  exact ⟨N,fun n hn => Rat.le_trans (hN n hn) (T_le_S n)⟩

#print axioms shift_rule
#print axioms canonical_shift
#print axioms shifted_support
#print axioms shift_weight_exact
#print axioms shift_weight_bounds
#print axioms shift_divergence
#print axioms canonical_divergence
#print axioms bounded_iff_not
#print axioms shift_bounded
#print axioms T_le_S
#print axioms forced_sufficient

/-- Arithmetic deep predicate. Includes the strict middle condition,
and excludes zero independently of the selected-set definition. -/
def DeepAt (n L F d : Nat) : Prop :=
  0<d ∧ L≤d ∧ d<n ∧ d*d<n ∧
    ∀ p, Prime p → p∣n-d → F*d<p

theorem deep_selected {n L F d : Nat} (hF : 1≤F)
    (h : DeepAt n L F d) : selected n d := by
  have hd : Candidate n d := ((step_fixed (selected_greedy n) d).mpr
    ((bracket (selected_greedy n) 1).1 d (rough_in_first h.1 h.2.2.1
      (fun p hp hpd => by
        have hh := h.2.2.2.2 p hp hpd
        have hm := Nat.mul_le_mul_right d hF
        omega)))).1
  have hr := rough_in_first h.1 hd.2.1 (fun p hp hpd => by
    have hh := h.2.2.2.2 p hp hpd
    have hm := Nat.mul_le_mul_right d hF
    omega)
  exact ((bracket (selected_greedy n) 1).1 d hr).2

noncomputable def lowerWeight (n L : Nat) : Rat :=
  (harmonic ((greedySupport n (selected n)).filter fun d => decide (d<L)))

noncomputable def deepWeight (n L F : Nat) : Rat :=
  open Classical in
  harmonic ((List.range n).filter fun d => decide (DeepAt n L F d))

noncomputable def jointWeight (n L F : Nat) : Rat :=
  lowerWeight n L + deepWeight n L F

noncomputable def fringeWeight (n L F : Nat) : Rat :=
  open Classical in
  harmonic ((greedySupport n (selected n)).filter
    fun d => decide (L≤d ∧ ¬DeepAt n L F d))

theorem harmonic_filter_partition (xs : List Nat) (P : Nat → Bool) :
    harmonic xs = harmonic (xs.filter P)+harmonic (xs.filter fun d => !P d) := by
  induction xs with
  | nil =>
    change (0:Rat)=0+0
    rw [Rat.zero_add]
  | cons a xs ih =>
    cases h : P a
    · rw [List.filter_cons_of_neg (by simp [h]),
        List.filter_cons_of_pos (by simp [h])]
      change recip a+harmonic xs = harmonic (xs.filter P)+
        (recip a+harmonic (xs.filter fun d => !P d))
      rw [ih]
      rw [Rat.add_left_comm]
    · rw [List.filter_cons_of_pos h,
        List.filter_cons_of_neg (by simp [h])]
      change recip a+harmonic xs =
        (recip a+harmonic (xs.filter P))+harmonic (xs.filter fun d => !P d)
      rw [ih,Rat.add_assoc]

theorem deep_support_eq (n L F : Nat) (hF : 1≤F) :
    (greedySupport n (selected n)).filter (fun d => open Classical in decide (DeepAt n L F d)) =
      (List.range n).filter (fun d => open Classical in decide (DeepAt n L F d)) := by
  classical
  unfold greedySupport
  rw [List.filter_filter]
  apply List.filter_congr
  intro d _
  by_cases hd : DeepAt n L F d
  · simp [hd,hd.1,deep_selected hF hd]
  · simp [hd]

/-- Exact decomposition for each endpoint, independent of any
asymptotic sieve estimate for the fringe. -/
theorem joint_partition (n L F : Nat) (hF : 1≤F) :
    S n = jointWeight n L F + fringeWeight n L F := by
  classical
  let xs := greedySupport n (selected n)
  let P : Nat → Bool := fun d => decide (d<L)
  let Q : Nat → Bool := fun d => decide (DeepAt n L F d)
  have h1 := harmonic_filter_partition xs P
  have h2 := harmonic_filter_partition (xs.filter (fun d => !P d)) Q
  have he : (xs.filter (fun d => !P d)).filter Q =
      xs.filter Q := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro d _
    by_cases h : DeepAt n L F d
    · have hh := h.2.1
      simp [P,Q,h,show ¬d<L by omega]
    · simp [P,Q,h]
  have hf : (xs.filter (fun d => !P d)).filter (fun d => !Q d) =
      xs.filter (fun d => decide (L≤d ∧ ¬DeepAt n L F d)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro d _
    change (!decide (DeepAt n L F d) && !decide (d<L)) =
      decide (L≤d ∧ ¬DeepAt n L F d)
    by_cases hd : d<L <;> by_cases he : DeepAt n L F d <;>
      simp [hd,he,show (L≤d) = (¬d<L) by apply propext; omega]
  rw [he,hf] at h2
  change harmonic xs =
    harmonic (xs.filter P)+deepWeight n L F+
      harmonic (xs.filter fun d => decide (L≤d ∧ ¬DeepAt n L F d))
  have hdeep : harmonic (xs.filter Q) = deepWeight n L F := by
    unfold deepWeight
    rw [show xs.filter Q = (List.range n).filter Q from deep_support_eq n L F hF]
  rw [hdeep] at h2
  rw [h1,h2,Rat.add_assoc]

theorem joint_le_S (n L F : Nat) (hF : 1≤F) :
    jointWeight n L F≤S n := by
  rw [joint_partition n L F hF]
  have hh := (Rat.add_le_add_left (c:=jointWeight n L F)).mpr
    (harmonic_nonneg (open Classical in
      (greedySupport n (selected n)).filter
        fun d => decide (L≤d ∧ ¬DeepAt n L F d)))
  rwa [Rat.add_zero] at hh

noncomputable def Joint (L F : Nat → Nat) (n : Nat) : Rat := jointWeight n (L n) (F n)

/-- If and only if, conditional only on an explicit uniformly bounded
fringe. Neither a mean bound nor different endpoints suffice. -/
theorem joint_divergence_iff (L F : Nat → Nat)
    (hF : ∀ n, 1≤F n)
    (B N₀ : Nat) (hfr : ∀ n, N₀≤n → fringeWeight n (L n) (F n)≤asRat B) :
    Diverges S ↔ Diverges (Joint L F) := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h (C+B)
    refine ⟨max N N₀,?_⟩
    intro n hn
    have hs := hN n (by omega)
    rw [joint_partition n (L n) (F n) (hF n),asRat_add] at hs
    have hb := Rat.le_trans hs
      ((Rat.add_le_add_left (c:=jointWeight n (L n) (F n))).mpr (hfr n (by omega)))
    exact Rat.add_le_add_right.mp hb
  · intro h C
    obtain ⟨N,hN⟩ := h C
    exact ⟨N,fun n hn => Rat.le_trans (hN n hn) (joint_le_S n _ _ (hF n))⟩

theorem joint_bounded_iff (L F : Nat → Nat)
    (hF : ∀ n, 1≤F n)
    (B N₀ : Nat) (hfr : ∀ n, N₀≤n → fringeWeight n (L n) (F n)≤asRat B) :
    Bounded S ↔ Bounded (Joint L F) := by
  rw [bounded_iff_not,bounded_iff_not,joint_divergence_iff L F hF B N₀ hfr]

noncomputable def primorial (Y : Nat) : Nat :=
  open Classical in
  ((List.range (Y+1)).filter fun p => decide (Prime p)).prod

theorem member_dvd_prod {xs : List Nat} {p : Nat} (hp : p∈xs) : p∣xs.prod := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hp with rfl|hm
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hm) (Nat.dvd_mul_left _ _)

theorem prime_dvd_primorial {Y p : Nat} (hp : Prime p) (h : p≤Y) :
    p∣primorial Y := by
  classical
  apply member_dvd_prod
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (by omega),decide_eq_true hp⟩

theorem prod_positive {xs : List Nat} (h : ∀ x∈xs,0<x) : 0<xs.prod := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem primorial_pos (Y : Nat) : 0<primorial Y := by
  classical
  unfold primorial
  apply prod_positive
  intro p hp
  have h := of_decide_eq_true (List.mem_filter.mp hp).2
  have := h.1
  omega

theorem prime_above (Y : Nat) : ∃ p, Prime p ∧ Y<p := by
  obtain ⟨p,hp,hd⟩ := prime_factor (by have := primorial_pos Y; omega : 1<primorial Y+1)
  refine ⟨p,hp,?_⟩
  by_cases h : Y<p
  · exact h
  · have hdiv := prime_dvd_primorial hp (by omega : p≤Y)
    have h1 := Nat.dvd_sub hd hdiv
    rw [show primorial Y+1-primorial Y=1 by omega,Nat.dvd_one] at h1
    have := hp.1
    omega

theorem primorial_eventually_ge (N : Nat) :
    ∃ Y₀, ∀ Y, Y₀≤Y → N≤primorial Y := by
  obtain ⟨p,hp,hN⟩ := prime_above N
  refine ⟨p,?_⟩
  intro Y hY
  have h := Nat.le_of_dvd (primorial_pos Y) (prime_dvd_primorial hp hY)
  omega

def PrimorialDivergence : Prop := Diverges (fun Y => S (primorial Y))
def PrimorialBounded : Prop := Bounded (fun Y => S (primorial Y))

theorem full_to_primorial (h : Diverges S) : PrimorialDivergence := by
  intro C
  obtain ⟨N,hN⟩ := h C
  obtain ⟨Y,hY⟩ := primorial_eventually_ge N
  exact ⟨Y,fun y hy => hN (primorial y) (hY y hy)⟩

theorem primorial_bounded_to_full (h : PrimorialBounded) : Bounded S := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro N
  obtain ⟨Y,hY⟩ := primorial_eventually_ge N
  obtain ⟨y,hy,hbad⟩ := hC Y
  exact ⟨primorial y,hY y hy,hbad⟩

/-- Actual endpoints with the minimal initial selected pattern.
This is only a fixed-prefix construction, not a bounded full sequence. -/
theorem primorial_multiple_kills_prefix {n D d : Nat}
    (hn : d<n) (hd : 1<d) (hD : d≤D) (hP : primorial D∣n) :
    ¬selected n d := by
  obtain ⟨p,hp,hpd⟩ := prime_factor hd
  have hpD := Nat.le_trans (Nat.le_of_dvd (by omega : 0<d) hpd) hD
  have hpn := Nat.dvd_trans (prime_dvd_primorial hp hpD) hP
  have hmark := Nat.dvd_sub hpn hpd
  intro hs
  have hz := greedy_zero (selected_greedy n) (by omega)
  have hc := ((selected_greedy n d).mp hs).2 0 (by omega) hz
  exact Nat.not_coprime_of_dvd_of_dvd hp.1 hmark hpn (by simpa using hc)

theorem one_selected {n : Nat} (hn : 1<n) : selected n 1 := by
  apply (selected_greedy n 1).mpr
  refine ⟨hn,?_⟩
  intro a ha _
  have he : a=0 := by omega
  subst a
  apply (coprime_iff_no_common_prime (by omega : 0<n-1)).mpr
  intro p hp hpd hpn
  have hh := Nat.dvd_sub (show p∣n by simpa using hpn) hpd
  rw [show n-(n-1)=1 by omega,Nat.dvd_one] at hh
  have := hp.1
  omega

theorem bounded_prefix_endpoints (D N : Nat) (hD : 1≤D) :
    ∃ n, N≤n ∧ D<n ∧ ∀ d, 0<d → d≤D → (selected n d ↔ d=1) := by
  let n := primorial D*(N+D+1)
  have hn : N+D+1≤n := by
    have hp := primorial_pos D
    exact Nat.le_trans (by omega : N+D+1≤1*(N+D+1))
      (Nat.mul_le_mul_right _ (by omega : 1≤primorial D))
  refine ⟨n,by omega,by omega,?_⟩
  intro d hd hdD
  constructor
  · intro hs
    by_cases he : d=1
    · exact he
    · exact False.elim (primorial_multiple_kills_prefix (by omega : d<n)
        (by omega) hdD (Nat.dvd_mul_right _ _) hs)
  · intro he
    subst d
    exact one_selected (by omega)

#print axioms deep_selected
#print axioms joint_partition
#print axioms joint_le_S
#print axioms joint_divergence_iff
#print axioms joint_bounded_iff
#print axioms primorial_eventually_ge
#print axioms full_to_primorial
#print axioms primorial_bounded_to_full
#print axioms bounded_prefix_endpoints

/-- Every prime at most n is claimed exactly once by a selected mark,
including the anchor. The deadline is the offset of its own prime mark. -/
theorem prime_first_claim {n p : Nat} (hp : Prime p) (hpn : p≤n) :
    let a := owner n (selected n) p
    a≤n-p ∧ a<n ∧ selected n a ∧ p∣n-a ∧
      ∀ b, selected n b → p∣n-b → b=a := by
  dsimp
  have hg := selected_greedy n
  have ht := prime_deadline (greedy_to_schedule hg) hp hpn
  have hpos := hp.1
  have han : owner n (selected n) p<n := by omega
  have ha := (owner_spec hg hp han).mp rfl
  exact ⟨ht,han,ha.1,ha.2,fun b hb hpb =>
    unique_owner hg hp hb ha.1 hpb ha.2⟩

/-- Rejection is strict causal ownership, not simply divisibility
by a label appearing somewhere in the completed scan. -/
theorem rejection_claimed_iff {n d : Nat} (hd : d<n) :
    ¬selected n d ↔ ∃ p, Prime p ∧ p∣n-d ∧ owner n (selected n) p<d := by
  classical
  have hg := selected_greedy n
  rw [greedy_iff_fresh hg d]
  constructor
  · intro h
    by_cases he : ∃ p, Prime p ∧ p∣n-d ∧ owner n (selected n) p<d
    · exact he
    · exfalso
      apply h
      refine ⟨hd,?_⟩
      intro p hp hpd
      by_cases hh : d≤owner n (selected n) p
      · exact hh
      · exact False.elim (he ⟨p,hp,hpd,by omega⟩)
  · rintro ⟨p,hp,hpd,ht⟩ hf
    have hh := hf.2 p hp hpd
    omega

theorem recip_antitone {a b : Nat} (ha : 0<a) (hab : a≤b) :
    recip b≤recip a := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a=b+1
    · rw [h]
      exact Rat.le_refl
    · have hba : a≤b := by omega
      exact Rat.le_trans (recip_step_bounds b (by omega)).1 (ih hba)

theorem harmonic_card_floor (xs : List Nat) (D : Nat)
    (h : ∀ d∈xs, 0<d ∧ d≤D) :
    asRat xs.length*recip D≤harmonic xs := by
  induction xs with
  | nil => change (0:Rat)*recip D≤0; rw [Rat.zero_mul]; exact Rat.le_refl
  | cons d ds ih =>
    have hd := h d (by simp)
    have hh := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change asRat (ds.length+1)*recip D≤recip d+harmonic ds
    rw [asRat_add,Rat.add_mul,show asRat 1=1 by rfl,Rat.one_mul]
    rw [Rat.add_comm (asRat ds.length*recip D)]
    exact add_le_add (recip_antitone hd.1 hd.2) hh

noncomputable def prefixSupport (n D : Nat) : List Nat :=
  (greedySupport n (selected n)).filter fun d => decide (d≤D)

theorem prefix_mass_le (n D : Nat) : harmonic (prefixSupport n D)≤S n := by
  unfold prefixSupport S greedyCost
  have hh := harmonic_filter_le (greedySupport n (selected n))
    (fun d => decide (d≤D)) (fun _ => true) (fun _ _ => rfl)
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at hh
  exact hh

/-- An actual bounded-weight endpoint has a simultaneous count budget
at every positive cutoff; not an average over endpoints. -/
theorem bounded_prefix_count {n D C : Nat} (hD : 0<D) (h : S n≤asRat C) :
    (prefixSupport n D).length≤C*D := by
  classical
  have hfloor := harmonic_card_floor (prefixSupport n D) D (by
    intro d hd
    obtain ⟨hs,hb⟩ := List.mem_filter.mp hd
    have hpos := (of_decide_eq_true (List.mem_filter.mp hs).2).1
    exact ⟨hpos,of_decide_eq_true hb⟩)
  have hb := Rat.le_trans hfloor (Rat.le_trans (prefix_mass_le n D) h)
  have hm := Rat.mul_le_mul_of_nonneg_right hb
    (show 0≤asRat D from Rat.natCast_nonneg)
  have hmul : recip D*asRat D=1 := by
    unfold recip asRat
    exact Rat.div_mul_cancel (by
      change (D:Rat)≠0
      exact fun h => (by omega : D≠0) (Rat.natCast_eq_zero_iff.mp h))
  rw [Rat.mul_assoc,hmul,Rat.mul_one] at hm
  change ((prefixSupport n D).length:Rat)≤(C:Rat)*(D:Rat) at hm
  rw [←Rat.natCast_mul] at hm
  exact Rat.natCast_le_natCast.mp hm

#print axioms prime_first_claim
#print axioms rejection_claimed_iff
#print axioms bounded_prefix_count

/-- A sequence in this statement tends to infinity because n(j)>=j.
This is an equivalence of propositions, not an exhibited sequence. -/
def BoundedSequence (f : Nat → Rat) : Prop :=
  ∃ C : Nat, ∃ ns : Nat → Nat, (∀ j, j≤ns j) ∧
    ∀ j, f (ns j)≤asRat C

theorem bounded_sequence_iff {f : Nat → Rat} :
    Bounded f ↔ BoundedSequence f := by
  classical
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,fun j => Classical.choose (hC j),?_ ,?_⟩
    · intro j
      exact (Classical.choose_spec (hC j)).1
    · intro j
      exact (Rat.le_total ..).resolve_left (Classical.choose_spec (hC j)).2
  · rintro ⟨C,ns,hn,hcost⟩
    refine ⟨C+1,fun N => ⟨ns N,hn N,?_⟩⟩
    intro h
    have hh := Rat.le_trans h (hcost N)
    change ((C+1:Nat):Rat)≤(C:Rat) at hh
    have := Rat.natCast_le_natCast.mp hh
    omega

theorem forced_bounded_necessary (h : Bounded S) : Bounded T := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro N
  obtain ⟨n,hn,hbad⟩ := hC N
  exact ⟨n,hn,fun hh => hbad (Rat.le_trans hh (T_le_S n))⟩

def JointComponentsBounded (L F : Nat → Nat) : Prop :=
  ∃ C : Nat, ∀ N, ∃ n, N≤n ∧
    lowerWeight n (L n)≤asRat C ∧ deepWeight n (L n) (F n)≤asRat C

theorem joint_components_iff (L F : Nat → Nat) :
    Bounded (Joint L F) ↔ JointComponentsBounded L F := by
  classical
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,?_⟩
    intro N
    obtain ⟨n,hn,hbad⟩ := hC N
    have hJ : Joint L F n≤asRat C := (Rat.le_total ..).resolve_left hbad
    have hl : 0≤lowerWeight n (L n) := harmonic_nonneg _
    have hd : 0≤deepWeight n (L n) (F n) := harmonic_nonneg _
    have h1 := add_le_add (Rat.le_refl (a:=lowerWeight n (L n))) hd
    have h2 := add_le_add hl (Rat.le_refl (a:=deepWeight n (L n) (F n)))
    rw [Rat.add_zero] at h1
    rw [Rat.zero_add] at h2
    exact ⟨n,hn,Rat.le_trans h1 hJ,Rat.le_trans h2 hJ⟩
  · rintro ⟨C,hC⟩
    refine ⟨C+C+1,?_⟩
    intro N
    obtain ⟨n,hn,hl,hd⟩ := hC N
    refine ⟨n,hn,?_⟩
    intro h
    have hh := add_le_add hl hd
    rw [←asRat_add] at hh
    have hb := Rat.le_trans h hh
    change ((C+C+1:Nat):Rat)≤((C+C:Nat):Rat) at hb
    have := Rat.natCast_le_natCast.mp hb
    omega

noncomputable def primorialMiddle (Y : Nat) : Rat :=
  harmonic ((greedySupport (primorial Y) (selected (primorial Y))).filter
    fun d => decide (Y<d ∧ d*d<primorial Y))

noncomputable def primorialOutside (Y : Nat) : Rat :=
  harmonic ((greedySupport (primorial Y) (selected (primorial Y))).filter
    fun d => !decide (Y<d ∧ d*d<primorial Y))

theorem primorial_partition (Y : Nat) :
    S (primorial Y)=primorialMiddle Y+primorialOutside Y :=
  harmonic_filter_partition _ _

/-- Only with an actual uniform outside-middle bound may a bounded
primorial middle subsequence be promoted to a bounded full sequence. -/
theorem primorial_middle_bounded_to_full
    (h : Bounded primorialMiddle) (B Y₀ : Nat)
    (hfr : ∀ Y, Y₀≤Y → primorialOutside Y≤asRat B) : Bounded S := by
  apply primorial_bounded_to_full
  obtain ⟨C,hC⟩ := h
  refine ⟨C+B+1,?_⟩
  intro N
  obtain ⟨Y,hy,hbad⟩ := hC (max N Y₀)
  refine ⟨Y,by omega,?_⟩
  intro hfull
  have hm : primorialMiddle Y≤asRat C := (Rat.le_total ..).resolve_left hbad
  have hsum := add_le_add hm (hfr Y (by omega))
  rw [←asRat_add,←primorial_partition] at hsum
  have hh := Rat.le_trans hfull hsum
  change ((C+B+1:Nat):Rat)≤((C+B:Nat):Rat) at hh
  have := Rat.natCast_le_natCast.mp hh
  omega

theorem range_filter_one_aux (t : Nat) :
    (List.range (t+2)).filter (fun d => decide (d=1)) = [1] := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t+1+2=(t+2)+1 by omega,List.range_succ,List.filter_append,ih]
    have hn : t+2≠1 := by omega
    simp [hn]

theorem prefix_mass_one {n D : Nat} (hD : 1≤D) (hn : D<n)
    (hP : primorial D∣n) : harmonic (prefixSupport n D)=1 := by
  classical
  unfold prefixSupport greedySupport
  rw [List.filter_filter]
  have he : (List.range n).filter
      (fun d => decide (d≤D) && decide (0<d ∧ selected n d)) =
      (List.range n).filter (fun d => decide (d=1)) := by
    apply List.filter_congr
    intro d hd
    have hdn := List.mem_range.mp hd
    by_cases h1 : d=1
    · subst d
      simp [hD,one_selected (by omega : 1<n)]
    · by_cases h0 : d=0
      · subst d
        simp
      · by_cases hcut : d≤D
        · have hno := primorial_multiple_kills_prefix hdn (by omega : 1<d) hcut hP
          simp [hcut,h1,hno]
        · simp [hcut,h1]
  rw [he,show n=(n-2)+2 by omega,range_filter_one_aux]
  change recip 1+0=1
  rw [recip_one,Rat.add_zero]

noncomputable def prefixKillSequence (j : Nat) : Nat := primorial j*(j+1)

theorem prefixKillSequence_control (j : Nat) (hj : 1≤j) :
    j<prefixKillSequence j ∧ harmonic (prefixSupport (prefixKillSequence j) j)=1 := by
  have hp := primorial_pos j
  have hn : j+1≤prefixKillSequence j := by
    unfold prefixKillSequence
    exact Nat.le_trans (by omega : j+1≤1*(j+1))
      (Nat.mul_le_mul_right _ (by omega : 1≤primorial j))
  exact ⟨by omega,prefix_mass_one hj (by omega) (Nat.dvd_mul_right _ _)⟩

#print axioms bounded_sequence_iff
#print axioms forced_bounded_necessary
#print axioms joint_components_iff
#print axioms primorial_partition
#print axioms primorial_middle_bounded_to_full
#print axioms prefix_mass_one
#print axioms prefixKillSequence_control

end Erdos460.ExactQuestions
