/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import ReflectedBand

/-! A common residue schedule for every finite horizon, and a height
obstruction for any increasing blocker chain at one actual endpoint. -/
open Finset
namespace Erdos460.ReflectedBand
noncomputable section
open scoped Classical

/-- The original clean hypothesis cannot be iterated on disjoint bands. -/
theorem clean_incompatible {D E n : ℕ} (hn : Clean D n) (hne : (band D).Nonempty)
    (h : 2*D ≤ E) : ¬ Clean E n := by
  intro he
  obtain ⟨p,hp⟩ := hne
  have a := mem_filter.mp hp
  exact hn.2.2 p hp (he.2.1 p a.2 ((mem_Ioc.mp a.1).2.trans h))

def afterPrime (q : ℕ) := Nat.find (Nat.exists_infinite_primes (q+1))

private theorem afterSpec (q : ℕ) : q < afterPrime q ∧ (afterPrime q).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (q+1))

private theorem afterLe {q p : ℕ} (h : q < p) (hp : p.Prime) : afterPrime q ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes (q+1)) ⟨h,hp⟩

def schedule (D q : ℕ) := if q ≤ D then 0 else afterPrime q

def primesThrough (H : ℕ) := (Icc 2 H).filter Nat.Prime

def period (H : ℕ) := ∏ p ∈ primesThrough H, p

/-- All horizons use restrictions of the same assignment, even at the last
prime of a horizon. Only the realizing integer changes. -/
def Tracks (D H n : ℕ) : Prop :=
  H < n ∧ ∀ q : ℕ, q.Prime → q ≤ H → n % q = schedule D q % q

theorem tracks_bounded (D H K : ℕ) :
    ∃ n ≥ K, n < K+H+1+period H ∧ Tracks D H n := by
  let P := primesThrough H
  have prime (q : ℕ) (hq : q ∈ P) : q.Prime := (mem_filter.mp hq).2
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset (schedule D) (fun q => q) P
    (fun q hq => (prime q hq).ne_zero) (by
      intro p hp q hq ne
      exact (prime p hp).coprime_iff_not_dvd.mpr
        (fun dvd => ne ((Nat.prime_dvd_prime_iff_eq (prime p hp) (prime q hq)).mp dvd)))
  let W := period H
  have hw : 0 < W := prod_pos (fun q hq => (prime q hq).pos)
  let b := K+H+1
  let r := z + W - b%W
  have hmod := Nat.mod_lt b hw
  have hsmall := Nat.mod_lt r hw
  refine ⟨b + r%W, by dsimp [b]; omega, by change b + r%W < b + W; omega,
    by dsimp [b]; omega, ?_⟩
  intro q hq le
  have hmem : q ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,le⟩,hq⟩
  have hd : q ∣ W := dvd_prod_of_mem (fun i => i) hmem
  have eq : b+r%W ≡ z [MOD W] := by
    have e : b%W + r = z + W := by dsimp [r]; omega
    change (b+r%W)%W = z%W
    calc
      _ = (b%W + r)%W := by rw [Nat.add_mod b, Nat.mod_mod, Nat.add_mod (b%W) r W, Nat.mod_mod]
      _ = z%W := by rw [e, Nat.add_mod_right]
  exact (eq.of_dvd hd).trans (hz q hmem)

theorem support_iff {D H n q : ℕ} (h : Tracks D H n) (hq : q.Prime) (le : q ≤ H) :
    q ∣ n ↔ q ≤ D := by
  rw [Nat.dvd_iff_mod_eq_zero, h.2 q hq le]
  by_cases a : q ≤ D
  · simp [schedule,a]
  · have ne := (afterSpec q).1.ne
    have no : ¬ q ∣ afterPrime q :=
      fun d => ne ((Nat.prime_dvd_prime_iff_eq hq (afterSpec q).2).mp d)
    simp only [schedule, ite_eq_right a, ← Nat.dvd_iff_mod_eq_zero]
    exact iff_of_false no a

/-- Each next prime is lost to the preceding one at this same endpoint. -/
theorem chain_edge {D H n q : ℕ} (h : Tracks D H n) (hq : q.Prime)
    (lo : D < q) (hi : afterPrime q ≤ H) : q ∣ n - afterPrime q := by
  apply (Nat.modEq_iff_dvd' (hi.trans h.1.le)).mp
  change afterPrime q % q = n % q
  rw [h.2 q hq ((afterSpec q).1.le.trans hi)]
  simp [schedule,not_le.mpr lo]

private theorem loses {n a q : ℕ} (hne : 1 < n-a) (hq : q.Prime)
    (le : q ≤ a) (hd : q ∣ n-a) : ¬ Rough (n-a) a := by
  rintro (e | h)
  · omega
  · exact (not_lt_of_ge le) (h q hq hd)

/-- With one fixed cutoff and one endpoint, the only rough prime offset
through any prescribed horizon is the first prime after the cutoff.
Below its square this classifies every positive offset. -/
theorem exact_prefix {D H n a : ℕ} (h : Tracks D H n)
    (ha : 0 < a) (le : a ≤ H) (hsize : a+1 < n)
    (kind : a.Prime ∨ a < afterPrime D ^ 2) :
    Rough (n-a) a ↔ a = 1 ∨ a = afterPrime D := by
  have big : 1 < n-a := by omega
  constructor
  · intro hr
    by_cases one : a = 1
    · exact Or.inl one
    have small (q : ℕ) (hq : q.Prime) (hd : q ∣ a) : D < q := by
      have hqa := Nat.le_of_dvd ha hd
      by_contra! low
      have dn := (support_iff h hq (hqa.trans le)).mpr low
      exact loses big hq hqa (Nat.dvd_sub dn hd) hr
    have pr : a.Prime := by
      by_contra np
      have lo := afterLe (small a.minFac (Nat.minFac_prime one) (Nat.minFac_dvd a))
        (Nat.minFac_prime one)
      exact (not_le_of_gt (kind.resolve_left np))
        ((Nat.pow_le_pow_left lo 2).trans (Nat.minFac_sq_le_self ha np))
    have low := afterLe (small a pr (dvd_refl _)) pr
    right
    by_contra ne
    let S := (Ico (afterPrime D) a).filter Nat.Prime
    have hs : S.Nonempty := ⟨afterPrime D,mem_filter.mpr
      ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,(afterSpec D).2⟩⟩
    let q := S.max' hs
    have hq : q ∈ S := max'_mem _ hs
    obtain ⟨rangeq,pq⟩ := mem_filter.mp hq
    have bounds := mem_Ico.mp rangeq
    have eq : afterPrime q = a := by
      have u := afterLe bounds.2 pr
      by_contra no
      have w := afterSpec q
      have mem : afterPrime q ∈ S :=
        mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,w.2⟩
      exact (not_le_of_gt w.1) (le_max' S _ mem)
    have e := chain_edge h pq ((afterSpec D).1.trans_le bounds.1) (eq.le.trans le)
    rw [eq] at e
    exact loses big pq bounds.2.le e hr
  · rintro (rfl | rfl)
    · exact Or.inr fun q hq _ => hq.one_lt
    · right
      intro q hq hd
      by_contra! qle
      have pq := (afterSpec D).2
      have qlo : D < q := by
        by_contra! low
        have dn := (support_iff h hq (qle.trans le)).mpr low
        have dq := (Nat.dvd_sub_iff_right (le.trans h.1.le) dn).mp hd
        exact (low.trans_lt (afterSpec D).1).ne ((Nat.prime_dvd_prime_iff_eq hq pq).mp dq)
      have eq := le_antisymm qle (afterLe qlo hq)
      subst q
      have dn := (Nat.dvd_sub_iff_left (le.trans h.1.le) (dvd_refl _)).mp hd
      exact (not_le_of_gt (afterSpec D).1) ((support_iff h pq le).mp dn)

private theorem period_le (H : ℕ) : period H ≤ 4 ^ H := by
  have eq : primesThrough H = (range (H+1)).filter Nat.Prime := by
    ext q
    simp only [primesThrough, mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_,le⟩,pr⟩
      exact ⟨by omega,pr⟩
    · rintro ⟨lt,pr⟩
      exact ⟨⟨pr.two_le,by omega⟩,pr⟩
  unfold period
  rw [eq]
  exact primorial_le_four_pow H

/-- Arbitrarily many consecutive empty dyadic shells at one endpoint.
The first shell starts just above p. All primes in (D,H] miss n.
The same assignment also blocks every prime offset above p through H. -/
theorem simultaneous_void (k K D : ℕ) (hD : 2^k < D) (h : 2 ≤ D) :
    ∃ p n : ℕ, p.Prime ∧ D < p ∧ p ≤ 2*D ∧ K ≤ n ∧
      p^2 < n ∧ n ≤ K + p^2 + 4^(p^2) ∧ Clean D n ∧
      (∀ q : ℕ, q.Prime → q ≤ p^2 → (q ∣ n ↔ q ≤ D)) ∧
      (∀ a : ℕ, 0 < a → a < p^2 → (Rough (n-a) a ↔ a = 1 ∨ a = p)) ∧
      (∀ a : ℕ, p < a → a ≤ 2^k*p → ¬ Rough (n-a) a) := by
  let p := afterPrime D
  have lo : D < p := (afterSpec D).1
  obtain ⟨r,pr,lr,ur⟩ := Nat.exists_prime_lt_and_le_two_mul D (by omega)
  have hi : p ≤ 2*D := (afterLe lr pr).trans ur
  have cut : 2*D ≤ p^2 := by nlinarith
  obtain ⟨n,late,ub,tr⟩ := tracks_bounded D (p^2) K
  have hn := tr.1
  have size := period_le (p^2)
  have clean : Clean D n := by
    refine ⟨by omega, ?_, ?_⟩
    · intro q hq le
      exact (support_iff tr hq (by omega)).mpr le
    · intro q hq
      obtain ⟨mem,prq⟩ := mem_filter.mp hq
      obtain ⟨l,u⟩ := mem_Ioc.mp mem
      exact fun d => (not_le_of_gt l) ((support_iff tr prq (u.trans cut)).mp d)
  have profile (a : ℕ) (pos : 0 < a) (lt : a < p^2) :
      Rough (n-a) a ↔ a = 1 ∨ a = p :=
    exact_prefix tr pos lt.le (by omega) (Or.inr lt)
  refine ⟨p,n,(afterSpec D).2,lo,hi,late,hn,by omega,clean,
    fun _ hq le => support_iff tr hq le, profile, ?_⟩
  intro a ha le rough
  have up : 2^k*p < p^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (hD.trans lo) (by omega)
  have := (profile a (by omega) (le.trans_lt up)).mp rough
  omega

private theorem distinct_divisors (S : Finset ℕ) (M : ℕ)
    (pr : ∀ q ∈ S, Nat.Prime q) (div : ∀ q ∈ S, q ∣ M) :
    (∏ q ∈ S, q) ∣ M := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp]
    have pp := pr p (mem_insert_self _ _)
    have ps : ∀ q ∈ S, Nat.Prime q := fun q hq => pr q (mem_insert_of_mem hq)
    have co : Nat.Coprime p (∏ q ∈ S, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply pp.coprime_iff_not_dvd.mpr
      intro d
      exact hp (((Nat.prime_dvd_prime_iff_eq pp (ps q hq)).mp d).symm ▸ hq)
    exact co.mul_dvd_of_dvd_of_dvd (div p (mem_insert_self _ _))
      (ih ps (fun q hq => div q (mem_insert_of_mem hq)))

/-- Pool every short edge from every scale, counting each source once.
For gaps 2,4,...,2b the product of the distinct sources divides the
single falling product (n-2)(n-4)...(n-2b). -/
theorem short_edge_product {n b : ℕ} (S : Finset ℕ)
    (pr : ∀ q ∈ S, Nat.Prime q)
    (edges : ∀ q ∈ S, ∃ j ∈ Icc 1 b, q + 2*j ≤ n ∧ q ∣ n-(q+2*j)) :
    (∏ q ∈ S, q) ∣ ∏ j ∈ Icc 1 b, (n-2*j) := by
  apply distinct_divisors _ _ pr
  intro q hq
  obtain ⟨j,hj,le,hd⟩ := edges q hq
  have e := Nat.dvd_add (dvd_refl q) hd
  rw [show q+(n-(q+2*j)) = n-2*j by omega] at e
  exact e.trans (dvd_prod_of_mem (fun j => n-2*j) hj)

/-- A fixed endpoint cannot carry a long increasing prime path in a
narrow interval. For every b, all but at most span/(2b+2) edges have
gap at most 2b and must fit into b factors strictly below n. -/
theorem path_height {n k Q b : ℕ} (v : ℕ → ℕ) (inc : StrictMono v)
    (base : 2 < Q) (start : Q ≤ v 0) (stop : v k ≤ n)
    (pr : ∀ i ≤ k, Nat.Prime (v i))
    (edges : ∀ i < k, v i ∣ n-v (i+1)) (hb : 2*b < n) :
    Q ^ (k - (v k - v 0) / (2*b+2)) ≤ n ^ b := by
  let gap := fun i => v (i+1) - v i
  let S := (range k).filter fun i => gap i ≤ 2*b
  have ev (i : ℕ) (hi : i < k) : gap i % 2 = 0 := by
    have odd (j : ℕ) (hj : j ≤ k) := (pr j hj).eq_two_or_odd.resolve_left
      ((base.trans_le (start.trans (inc.monotone (Nat.zero_le j)))).ne')
    have h₁ := odd i hi.le
    have h₂ := odd (i+1) hi
    have h₃ := inc (Nat.lt_succ_self i)
    unfold gap
    omega
  have count : k - (v k - v 0) / (2*b+2) ≤ S.card := by
    have total : (∑ i ∈ range k, gap i) = v k - v 0 := by
      have eq : (∑ i ∈ range k, gap i) + v 0 = v k := by
        suffices ∀ t, (∑ i ∈ range t, gap i) + v 0 = v t from this k
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [sum_range_succ]
          have h : v t < v (t+1) := inc (Nat.lt_succ_self t)
          unfold gap at *
          omega
      omega
    have sub : S ⊆ range k := filter_subset _ _
    have low : (k-S.card)*(2*b+2) ≤ v k - v 0 := by
      calc
        _ = ∑ _i ∈ range k \ S, (2*b+2) := by
          rw [sum_const, smul_eq_mul, card_sdiff_of_subset sub, card_range]
        _ ≤ ∑ i ∈ range k \ S, gap i := by
          apply sum_le_sum
          intro i hi
          obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
          have he := ev i (mem_range.mp h1)
          have hg : ¬ gap i ≤ 2*b := fun e => h2 (mem_filter.mpr ⟨h1,e⟩)
          omega
        _ ≤ ∑ i ∈ range k, gap i := sum_le_sum_of_subset (sdiff_subset)
        _ = _ := total
    have z := (Nat.le_div_iff_mul_le (by omega : 0 < 2*b+2)).mpr low
    omega
  have src (q : ℕ) (hq : q ∈ S.image v) : q.Prime ∧ Q ≤ q := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact ⟨pr i (mem_range.mp (mem_filter.mp hi).1).le,
      start.trans (inc.monotone (Nat.zero_le i))⟩
  have div : (∏ q ∈ S.image v, q) ∣ ∏ j ∈ Icc 1 b, (n-2*j) := by
    apply short_edge_product _ (fun q hq => (src q hq).1)
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨hir,small⟩ := mem_filter.mp hi
    have lt := mem_range.mp hir
    have even := ev i lt
    have pos : v i < v (i+1) := inc (Nat.lt_succ_self i)
    have top := (inc.monotone (show i+1 ≤ k from lt)).trans stop
    have gp : 0 < gap i := Nat.sub_pos_of_lt pos
    have eg : v i + 2*(gap i/2) = v (i+1) := by unfold gap at *; omega
    refine ⟨gap i/2,mem_Icc.mpr ⟨by omega, by omega⟩,?_⟩
    rw [eg]
    exact ⟨top, edges i lt⟩
  have positive : 0 < ∏ j ∈ Icc 1 b, (n-2*j) := by
    apply prod_pos
    intro j hj
    have := (mem_Icc.mp hj).2
    omega
  calc
    _ ≤ Q ^ (S.image v).card := Nat.pow_le_pow_right (by omega)
      (by rw [card_image_of_injective _ inc.injective]; exact count)
    _ = ∏ _q ∈ S.image v, Q := by rw [prod_const]
    _ ≤ ∏ q ∈ S.image v, q := prod_le_prod (fun q hq => (src q hq).2)
    _ ≤ ∏ j ∈ Icc 1 b, (n-2*j) := Nat.le_of_dvd positive div
    _ ≤ ∏ _j ∈ Icc 1 b, n := prod_le_prod (fun _ _ => Nat.sub_le _ _)
    _ = n ^ b := by rw [prod_const, Nat.card_Icc]; simp

/-- For any forest of distinct-source edges on a finite prime set V,
charge all of its paths at once. The loss in the exponent is paid per
root, even if the paths interlace or cross several dyadic boundaries. -/
theorem forest_height {n Q H b : ℕ} (V T : Finset ℕ) (f : ℕ → ℕ)
    (base : 2 < Q) (top : H ≤ n) (hb : 2*b < n)
    (verts : ∀ p ∈ V, Q ≤ p ∧ p ≤ H ∧ p.Prime)
    (targets : T ⊆ V) (inj : Set.InjOn f (T : Set ℕ))
    (edges : ∀ p ∈ T, f p ∈ V ∧ f p < p ∧ f p ∣ n-p) :
    Q ^ (T.card - ((V.card-T.card)*(H-Q)) / (2*b+2)) ≤ n ^ b := by
  have sources : T.image f ⊆ V := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact (edges p hp).1
  have span : (∑ p ∈ T, (p-f p)) ≤ (V.card-T.card)*(H-Q) := by
    have lo : (V.card-T.card)*Q ≤ ∑ p ∈ V \ T, p := by
      calc
        _ = ∑ _p ∈ V \ T, Q := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset targets]
        _ ≤ _ := sum_le_sum fun p hp => (verts p (mem_sdiff.mp hp).1).1
    have hi : (∑ q ∈ V \ T.image f, q) ≤ (V.card-T.card)*H := by
      calc
        _ ≤ ∑ _q ∈ V \ T.image f, H :=
          sum_le_sum fun q hq => (verts q (mem_sdiff.mp hq).1).2.1
        _ = _ := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset sources, card_image_of_injOn inj]
    have a : (∑ p ∈ V \ T, p) + (∑ p ∈ T, p) = ∑ p ∈ V, p := sum_sdiff targets
    have c : (∑ p ∈ V \ T.image f, p) + (∑ p ∈ T.image f, p) = ∑ p ∈ V, p := sum_sdiff sources
    rw [sum_image inj] at c
    have eq : (∑ p ∈ T, (p-f p)) + (∑ p ∈ T, f p) = ∑ p ∈ T, p := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun p hp => Nat.sub_add_cancel (edges p hp).2.1.le
    rw [Nat.mul_sub]
    omega
  let S := T.filter fun p => p-f p ≤ 2*b
  have sub : S ⊆ T := filter_subset _ _
  have ev (p : ℕ) (hp : p ∈ T) : (p-f p) % 2 = 0 := by
    have a := verts p (targets hp)
    have c := verts _ (edges p hp).1
    have op := a.2.2.eq_two_or_odd
    have oq := c.2.2.eq_two_or_odd
    have := (edges p hp).2.1
    omega
  have low : (T.card-S.card)*(2*b+2) ≤ (V.card-T.card)*(H-Q) := by
    calc
      _ = ∑ _p ∈ T \ S, (2*b+2) := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset sub]
      _ ≤ ∑ p ∈ T \ S, (p-f p) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
        have even := ev p h1
        have big : ¬ p-f p ≤ 2*b := fun e => h2 (mem_filter.mpr ⟨h1,e⟩)
        omega
      _ ≤ ∑ p ∈ T, (p-f p) := sum_le_sum_of_subset sdiff_subset
      _ ≤ _ := span
  have count := (Nat.le_div_iff_mul_le (by omega : 0 < 2*b+2)).mpr low
  have inside (q : ℕ) (hq : q ∈ S.image f) := verts q
    (sources (image_subset_image sub hq))
  have div : (∏ q ∈ S.image f, q) ∣ ∏ j ∈ Icc 1 b, (n-2*j) := by
    apply short_edge_product _ (fun q hq => (inside q hq).2.2)
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨ht,gap⟩ := mem_filter.mp hp
    have even := ev p ht
    have lt := (edges p ht).2.1
    have eg : f p + 2*((p-f p)/2) = p := by omega
    refine ⟨(p-f p)/2, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [eg]
    exact ⟨(verts p (targets ht)).2.1.trans top, (edges p ht).2.2⟩
  have pos : 0 < ∏ j ∈ Icc 1 b, (n-2*j) := by
    apply prod_pos
    intro j hj
    have := (mem_Icc.mp hj).2
    omega
  have sinj : Set.InjOn f (S : Set ℕ) := fun _ hx _ hy e => inj (sub hx) (sub hy) e
  calc
    _ ≤ Q ^ (S.image f).card := Nat.pow_le_pow_right (by omega)
      (by rw [card_image_of_injOn sinj]; omega)
    _ = ∏ _q ∈ S.image f, Q := by rw [prod_const]
    _ ≤ ∏ q ∈ S.image f, q := prod_le_prod (fun q hq => (inside q hq).1)
    _ ≤ ∏ j ∈ Icc 1 b, (n-2*j) := Nat.le_of_dvd pos div
    _ ≤ ∏ _j ∈ Icc 1 b, n := prod_le_prod (fun _ _ => Nat.sub_le _ _)
    _ = n ^ b := by rw [prod_const, Nat.card_Icc]; simp

end
end Erdos460.ReflectedBand
#print axioms Erdos460.ReflectedBand.clean_incompatible
#print axioms Erdos460.ReflectedBand.tracks_bounded
#print axioms Erdos460.ReflectedBand.support_iff
#print axioms Erdos460.ReflectedBand.chain_edge
#print axioms Erdos460.ReflectedBand.exact_prefix
#print axioms Erdos460.ReflectedBand.short_edge_product
#print axioms Erdos460.ReflectedBand.path_height
#print axioms Erdos460.ReflectedBand.simultaneous_void
#print axioms Erdos460.ReflectedBand.forest_height
