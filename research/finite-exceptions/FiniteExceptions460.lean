module
public import OddCentre460
public import Mathlib.Data.Nat.Factorial.Basic
public import SparseCentre

/-!
# A bounded number of exceptional primes in Erdős 460

A centre c is any positive offset. A prime q is exceptional through B
when q ≤ B and q does not divide n-c. Its identity may depend on n.

If c was rejected, boundedly many exceptions force a large proper sum
through B, uniformly once B is large. The opposite case has a bounded
full prefix. No hypothesis is imposed on primes larger than B.
-/
@[expose] public section

namespace FCReference.Erdos460.FiniteExceptions
open Finset
open Erdos460.Acquisition.OddCore

variable {c n B R p a : ℕ}

/-- Match the recursive strict rule with the reference's finite scan,
including its explicit unconditional entry at 1. -/
theorem prefix_matches (n t : ℕ) (ht : t<n) (a : ℕ) :
    a ∈ greedyPrefix true n t ↔ a≤t ∧ Erdos460.Acquisition.selected n a := by
  induction t generalizing a with
  | zero =>
    rw [greedyPrefix]
    simp only [ite_true,mem_singleton]
    constructor
    · rintro rfl
      exact ⟨le_rfl,Erdos460.Acquisition.greedy_zero (Erdos460.Acquisition.selected_greedy n) ht⟩
    · rintro ⟨h,_⟩; omega
  | succ t ih =>
    have he : (t+1=1 ∨ ∀ b ∈ greedyPrefix true n t, Nat.Coprime (n-(t+1)) (n-b)) ↔
        Erdos460.Acquisition.selected n (t+1) := by
      rw [Erdos460.Acquisition.selected_greedy n (t+1)]
      constructor
      · intro h
        refine ⟨ht,fun b hb hs => ?_⟩
        rcases h with h|h
        · have hb0 : b=0 := by omega
          rw [hb0,h,Nat.sub_zero]
          have heq : n-1+1=n := by omega
          conv_rhs => rw [← heq]
          simp
        · exact h b ((ih (by omega) b).mpr ⟨by omega,hs⟩)
      · rintro ⟨_,h⟩
        right
        intro b hb
        obtain ⟨hle,hb'⟩ := (ih (by omega) b).mp hb
        exact h b (by omega) hb'
    rw [greedyPrefix]
    split
    · rename_i hg
      rw [mem_insert,ih (by omega)]
      constructor
      · rintro (rfl|⟨ha,hb⟩)
        · exact ⟨le_rfl,he.mp hg⟩
        · exact ⟨by omega,hb⟩
      · rintro ⟨ha,hb⟩
        by_cases h : a=t+1
        · exact Or.inl h
        · exact Or.inr ⟨by omega,hb⟩
    · rename_i hg
      rw [ih (by omega)]
      constructor
      · rintro ⟨ha,hb⟩; exact ⟨by omega,hb⟩
      · rintro ⟨ha,hb⟩
        have hne : a≠t+1 := by rintro rfl; exact hg (he.mpr hb)
        exact ⟨by omega,hb⟩

theorem matches_scan (ha : 0<a) (hn : a<n) :
    a ∈ selected true n ↔ Erdos460.Acquisition.selected n a := by
  rw [selected,mem_filter,prefix_matches n (n-1) (by omega)]
  exact ⟨fun h => h.1.2,fun h => ⟨⟨by omega,h⟩,ha,hn⟩⟩

def errors (x B R : ℕ) : Finset ℕ :=
  (Ioc R B).filter fun q => q.Prime ∧ ¬q ∣ x

theorem few_of_card (x B R s : ℕ) (h : (errors x B R).card ≤ s) : few x B R s := by
  induction s generalizing R with
  | zero =>
    intro q hp hR hB
    by_contra hd
    have hm : q ∈ errors x B R := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hR,hB⟩,Nat.prime_def.mpr hp,hd⟩
    have := card_pos.mpr ⟨_,hm⟩
    omega
  | succ s ih =>
    intro q hp hR hB hd
    have hlt : errors x B q ⊂ errors x B R := by
      constructor
      · intro p hmem
        obtain ⟨hi,hp'⟩ := mem_filter.mp hmem
        obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hh⟩,hp'⟩
      · intro hh
        have hq : q ∈ errors x B R :=
          mem_filter.mpr ⟨mem_Ioc.mpr ⟨hR,hB⟩,Nat.prime_def.mpr hp,hd⟩
        exact (Nat.lt_irrefl _) (mem_Ioc.mp (mem_filter.mp (hh hq)).1).1
    have := card_lt_card hlt
    exact ih q (by omega)

noncomputable def mass (n c B : ℕ) (P : ℕ → Prop) : ℝ := by
  classical
  exact ∑ a ∈ (selected true n).filter (fun a => c<a ∧ a≤B ∧ P a), 1/(a:ℝ)

/-- First control the size of the exceptional primes. -/
theorem small_errors (c R : ℕ) (hc : 0<c) (T : ℝ) :
    ∃ L, c≤L ∧ ∀ B n, L≤B → B<n → c ∉ selected true n →
      few (n-c) L R 0 → T < mass n c B (Proper n) := by
  classical
  let C := c+cap R
  have hC : 0<C := by unfold C; omega
  have hCr : 0<(C:ℝ) := by exact_mod_cast hC
  obtain ⟨D,hd⟩ := PrimeTail.exists_large (C+R+1) (T*C)
  let P := (Icc (C+R+1) D).filter Nat.Prime
  let L := c+cap R*D
  refine ⟨L,by unfold L; omega,?_⟩
  intro B n hB hn hreject hf
  have hcL : c≤L := by unfold L; omega
  have hno : ¬ Erdos460.Acquisition.selected n c :=
    fun h => hreject ((matches_scan hc (by omega)).mpr h)
  obtain ⟨m,hm,hcap,ha,hb⟩ := multiplier (n-c) R
  have ho : ∀ p ∈ P, ∃ j, 0<j ∧ j≤m ∧ properChosen n (c+j*p) := by
    intro p hp
    obtain ⟨hi,pr⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have hmp := Nat.mul_le_mul hcap hu
    exact forced_owner (by omega : L<n) hno (Nat.prime_def.mp pr) (by omega)
      (by unfold C at hl; omega) hm (by unfold L; omega) hf ha hb
  let j (p : ℕ) := if hp : p ∈ P then Classical.choose (ho p hp) else 0
  have hj (p : ℕ) (hp : p ∈ P) : 0<j p ∧ j p≤m ∧ properChosen n (c+j p*p) := by
    have eq : j p = Classical.choose (ho p hp) := by simp [j,hp]
    rw [eq]
    exact Classical.choose_spec (ho p hp)
  let f (p : ℕ) := c+j p*p
  have hsub : P.image f ⊆ (selected true n).filter (fun a => c<a ∧ a≤B ∧ Proper n a) := by
    intro a ha'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha'
    obtain ⟨hlo,hhi,hsel,q,hq,hql,hqd⟩ := hj p hp
    obtain ⟨hi,pr⟩ := mem_filter.mp hp
    have hmp := Nat.mul_le_mul (hhi.trans hcap) (mem_Icc.mp hi).2
    have hpos := Nat.mul_pos hlo pr.pos
    have hle : f p ≤ B := by unfold f; unfold L at hB; omega
    have hgt : c < f p := by unfold f; omega
    exact mem_filter.mpr ⟨(matches_scan (by omega) (by omega)).mpr hsel,hgt,hle,
      q,Nat.prime_def.mpr hq,hql,hqd⟩
  have hinj : Set.InjOn f (↑P : Set ℕ) := by
    intro p hp q hq he
    have hdiv : p ∣ j q*q := by
      unfold f at he
      rw [← Nat.add_left_cancel he]
      exact Nat.dvd_mul_left _ _
    have pr := (mem_filter.mp hp).2
    have qr := (mem_filter.mp hq).2
    have hlarge := (mem_Icc.mp (mem_filter.mp hp).1).1
    obtain ⟨hlo,hhi,_⟩ := hj q hq
    rcases pr.dvd_mul.mp hdiv with hh|hh
    · have := Nat.le_of_dvd hlo hh
      unfold C at hlarge
      omega
    · exact (Nat.prime_dvd_prime_iff_eq pr qr).mp hh
  calc
    T < (∑ p ∈ P, 1/(p:ℝ))/C := (lt_div_iff₀ hCr).mpr hd
    _ ≤ ∑ p ∈ P, 1/(f p:ℝ) := by
      rw [sum_div]
      apply sum_le_sum
      intro p hp
      have pr := (mem_filter.mp hp).2
      obtain ⟨_,hhi,_⟩ := hj p hp
      have h1 := Nat.mul_le_mul_right p (hhi.trans hcap)
      have h2 := Nat.mul_le_mul_left c pr.pos
      rw [Nat.mul_one] at h2
      have h3 : f p ≤ p*C := by
        unfold C f
        rw [Nat.mul_comm p, Nat.add_mul]
        omega
      have h4 : 0<f p := by unfold f; omega
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h3)
    _ = ∑ a ∈ P.image f, 1/(a:ℝ) := by rw [sum_image hinj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

/-- The number of exceptions is bounded. Their sizes and identities are free. -/
theorem moving_errors (c R s : ℕ) (hc : 0<c) (T : ℝ) :
    ∃ L, c≤L ∧ ∀ B n, L≤B → B<n → c ∉ selected true n →
      few (n-c) B R s → T < mass n c B (Proper n) := by
  induction s generalizing R with
  | zero =>
    obtain ⟨L,hcL,h⟩ := small_errors c R hc T
    exact ⟨L,hcL,fun B n hB hn hno hf =>
      h B n hB hn hno (fun p hp hR hpL => hf p hp hR (by omega))⟩
  | succ s ih =>
    obtain ⟨D,hcD,h⟩ := small_errors c R hc T
    obtain ⟨E,_,he⟩ := ih D
    refine ⟨max D E,by omega,?_⟩
    intro B n hB hn hno hf
    by_cases hz : few (n-c) D R 0
    · exact h B n (by omega) hn hno hz
    · apply he B n (by omega) hn hno
      apply Classical.byContradiction
      intro hbad
      apply hz
      intro q hp hq hd
      by_contra hdiv
      exact hbad (few_mono (hf q hp hq (by omega) hdiv) hd)

#print axioms prefix_matches
#print axioms small_errors
#print axioms moving_errors
end FCReference.Erdos460.FiniteExceptions

namespace FCReference.Erdos460.FiniteExceptions
open Finset

variable {c n B s : ℕ}

/-- Rough offsets above c have gaps supported on the exceptional primes.
The same holds for all selected offsets above an accepted centre. -/
theorem upper (hc : 0<c) (hn : B<n)
    (hs : (errors (n-c) B 0).card ≤ s) (P : ℕ → Prop)
    (hP : ∀ a, c<a → a≤B → P a → Rough n a ∨ c ∈ selected true n) :
    mass n c B P ≤ (2:ℝ)^s := by
  classical
  let E := errors (n-c) B 0
  let A := (selected true n).filter (fun a => c<a ∧ a≤B ∧ P a)
  let f (a : ℕ) := a-c
  have pr : ∀ q ∈ E, q.Prime := fun _ h => (mem_filter.mp h).2.1
  have hsub : A.image f ⊆ PrimeTail.supported E B := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    obtain ⟨ha,hgt,hle,hpa⟩ := mem_filter.mp ha
    unfold PrimeTail.supported
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold f; omega,by unfold f; omega⟩,?_⟩
    intro q hq hqd
    unfold f at hqd
    have hqa := Nat.le_of_dvd (by omega : 0<a-c) hqd
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.pos,by omega⟩,hq,?_⟩
    intro hdiv
    have hd := Nat.dvd_sub hdiv hqd
    rw [show n-c-(a-c)=n-a by omega] at hd
    rcases hP a hgt hle hpa with hr|hsel
    · exact hr ⟨q,hq,by omega,hd⟩
    · have ha' := (matches_scan (by omega) (by omega)).mp ha
      have hc' := (matches_scan hc (by omega)).mp hsel
      have hcop := Erdos460.Acquisition.greedy_pairwise
        (Erdos460.Acquisition.selected_greedy n) ha' hc' (by omega)
      exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt hd hdiv hcop
  have hinj : Set.InjOn f (↑A : Set ℕ) := by
    intro a ha b hb he
    have h1 := (mem_filter.mp ha).2.1
    have h2 := (mem_filter.mp hb).2.1
    unfold f at he
    omega
  calc
    mass n c B P ≤ ∑ a ∈ A, 1/(f a:ℝ) := by
      apply sum_le_sum
      intro a ha
      have hgt := (mem_filter.mp ha).2.1
      have hpos : 0<f a := by unfold f; omega
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.sub_le a c))
    _ = ∑ d ∈ A.image f, 1/(d:ℝ) := by rw [sum_image hinj]
    _ ≤ ∑ d ∈ PrimeTail.supported E B, 1/(d:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ ∏ q ∈ E, ((q:ℝ)/((q:ℝ)-1)) := PrimeTail.smooth_bill_euler E B pr
    _ ≤ ∏ _q ∈ E, (2:ℝ) := by
      apply prod_le_prod₀
      · intro q hq
        have hq' : (1:ℝ) < q := by exact_mod_cast (pr q hq).one_lt
        exact div_nonneg (by positivity) (sub_nonneg.mpr hq'.le)
      · intro q hq
        have hq' : (2:ℝ) ≤ q := by exact_mod_cast (pr q hq).two_le
        apply (div_le_iff₀ (by linarith : 0<(q:ℝ)-1)).mpr
        linarith
    _ = (2:ℝ)^E.card := by rw [prod_const]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hs

/-- Uniform finite dichotomy. For each c and error budget s, a large
enough cutoff detects rejection by proper mass alone. -/
theorem dichotomy (c s : ℕ) (hc : 0<c) (T : ℝ) :
    ∃ L, c≤L ∧ ∀ B n, L≤B → B<n → (errors (n-c) B 0).card ≤ s →
      mass n c B (Rough n) ≤ (2:ℝ)^s ∧
      (c ∈ selected true n → mass n c B (fun _ => True) ≤ (2:ℝ)^s) ∧
      (c ∉ selected true n → T < mass n c B (Proper n)) := by
  obtain ⟨L,hcL,h⟩ := moving_errors c 0 s hc T
  refine ⟨L,hcL,?_⟩
  intro B n hB hn hs
  exact ⟨upper hc hn hs _ (fun _ _ _ hr => Or.inl hr),
    fun hsel => upper hc hn hs _ (fun _ _ _ _ => Or.inr hsel),
    fun hno => h B n hB hn hno (few_of_card _ _ _ _ hs)⟩

open Filter

/-- Part (i) for any sequence of rejected centres with a fixed positive
offset c and boundedly many exceptions up to a growing cutoff. -/
theorem rejected_limit (c s : ℕ) (hc : 0<c) (f b : ℕ → ℕ)
    (hb : Tendsto b atTop atTop)
    (h : ∀ᶠ i in atTop, b i < f i ∧ c ∉ selected true (f i) ∧
      (errors (f i-c) (b i) 0).card ≤ s) :
    Tendsto (fun i => properSum true (f i)) atTop atTop ∧
    Tendsto (fun i => totalSum true (f i)) atTop atTop := by
  classical
  have hp : Tendsto (fun i => properSum true (f i)) atTop atTop := by
    apply tendsto_atTop.2
    intro T
    obtain ⟨L,_,hd⟩ := dichotomy c s hc T
    apply ((tendsto_atTop.1 hb L).and h).mono
    rintro i ⟨hL,hn,hc',hs⟩
    have hgt := (hd (b i) (f i) hL hn hs).2.2 hc'
    apply le_trans hgt.le
    unfold mass properSum
    apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      obtain ⟨ha,_,_,hpa⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ha,hpa⟩
    · intros; positivity
  refine ⟨hp,tendsto_atTop.2 fun T => ?_⟩
  apply (tendsto_atTop.1 hp T).mono
  intro i hi
  apply le_trans hi
  unfold properSum totalSum
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)

#print axioms matches_scan
#print axioms few_of_card
#print axioms upper
#print axioms dichotomy
#print axioms rejected_limit
end FCReference.Erdos460.FiniteExceptions

namespace FCReference.Erdos460.FiniteExceptions
open Finset

/- Every even translate is unavailable after the first two decisions. -/
theorem even_missing {M c : ℕ} (hm : 0<M) (he : 2 ∣ M) (hc : 2≤c) :
    c ∉ selected true (M+c) := by
  intro hs
  have hh := (matches_scan (by omega) (by omega)).mp hs
  have hg := Erdos460.Acquisition.selected_greedy (M+c)
  have h0 := Erdos460.Acquisition.greedy_zero hg (by omega)
  have h1 : Erdos460.Acquisition.selected (M+c) 1 := by
    apply (matches_scan (by omega) (by omega)).mp
    apply mem_filter.mpr
    refine ⟨OddCentre.persist (t:=1) ?_ (by omega),by omega,by omega⟩
    rw [greedyPrefix]
    simp
  have hm' : 2 ∣ M+c-c := by simpa using he
  by_cases hn : 2 ∣ M+c
  · have hco := Erdos460.Acquisition.greedy_pairwise hg hh h0 (by omega)
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) hm' hn hco
  · have hco := Erdos460.Acquisition.greedy_pairwise hg hh h1 (by omega)
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) hm' (by omega) hco

/-- Every even base with at most s exceptional primes gives a whole block
of high values. The highly weighted proper offsets already lie at most B. -/
theorem uniform_blocks (s K : ℕ) (T : ℝ) :
    ∃ L, K≤L ∧ ∀ B M, L≤B → B<M → 2 ∣ M → (errors M B 0).card ≤ s →
      ∀ c, 2≤c → c≤K →
        mass (M+c) c B (Rough (M+c)) ≤ (2:ℝ)^s ∧
        T < mass (M+c) c B (Proper (M+c)) ∧
        T < properSum true (M+c) ∧ T < totalSum true (M+c) := by
  classical
  induction K with
  | zero => exact ⟨0,le_rfl,fun _ _ _ _ _ _ _ _ _ => by omega⟩
  | succ K ih =>
    obtain ⟨L,hL,ih⟩ := ih
    obtain ⟨D,hD,h⟩ := dichotomy (K+1) s (by omega) T
    refine ⟨max L D,by omega,?_⟩
    intro B M hB hm he hs c hc hck
    by_cases hle : c≤K
    · exact ih B M (by omega) hm he hs c hc hle
    have ec : c=K+1 := by omega
    subst c
    have hd := h B (M+(K+1)) (by omega) (by omega) (by simpa using hs)
    have hp := hd.2.2 (even_missing (by omega) he hc)
    have hp' : T < properSum true (M+(K+1)) := by
      apply lt_of_lt_of_le hp
      unfold mass properSum
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨ha,_,_,hpa⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨ha,hpa⟩
      · intros; positivity
    refine ⟨hd.1,hp,hp',lt_of_lt_of_le hp' ?_⟩
    unfold properSum totalSum
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)

/-- Every threshold is exceeded on arbitrarily long consecutive blocks.
The starting points themselves contain a full arithmetic progression. -/
theorem consecutive (k : ℕ) (T : ℝ) :
    ∃ Q : ℕ, 0<Q ∧ ∀ j : ℕ, 1≤j → ∀ i : ℕ, i<k →
      T < properSum true (j*Q+2+i) ∧ T < totalSum true (j*Q+2+i) := by
  obtain ⟨L,hL,h⟩ := uniform_blocks 0 (k+2) T
  let Q := Nat.factorial (L+1)
  have hq : L+1≤Q := Nat.self_le_factorial _
  refine ⟨Q,by omega,?_⟩
  intro j hj i hi
  have hjq := Nat.mul_le_mul_right Q hj
  rw [Nat.one_mul] at hjq
  have hall : ∀ p, 0<p → p≤L → p ∣ j*Q := fun p hp hpl =>
    Nat.dvd_trans (Nat.dvd_factorial hp (by omega : p≤L+1)) (Nat.dvd_mul_left Q j)
  have hz : errors (j*Q) L 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hmem
    obtain ⟨hi,_,hnd⟩ := mem_filter.mp hmem
    exact hnd (hall p (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2)
  have hh := h L (j*Q) le_rfl (by omega) (hall 2 (by decide) (by omega))
    (by rw [hz,card_empty]) (2+i) (by omega) (by omega)
  rw [Nat.add_assoc]
  exact hh.2.2

#print axioms uniform_blocks
#print axioms consecutive
end FCReference.Erdos460.FiniteExceptions
