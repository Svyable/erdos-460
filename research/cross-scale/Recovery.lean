module
public import ProblemSpec

@[expose] public section

namespace Erdos460.Recovery
open Finset

/-- Before testing p, no smaller prime has hit the offset a. -/
def Clear (n a p : ℕ) : Prop :=
  ∀ q < p, q.Prime → ¬ a ≡ n [MOD q]

/-- The least-blocker word, in threshold form. At a we stop at a+1,
so a rough offset emits no label. -/
def SameWord (D n m : ℕ) : Prop :=
  ∀ a, 1 ≤ a → a ≤ D → ∀ p ≤ a + 1, Clear n a p ↔ Clear m a p

theorem clear_iff_rough {n a : ℕ} (ha : a ≤ n) :
    Clear n a (a + 1) ↔ Rough (n - a) a := by
  constructor
  · intro h
    right
    intro q hq hd
    exact lt_of_not_ge fun hle =>
      h q (by omega) hq ((Nat.modEq_iff_dvd' ha).mpr hd)
  · intro h q hqa hq he
    have hd := (Nat.modEq_iff_dvd' ha).mp he
    rcases h with h | h
    · rw [h] at hd
      exact hq.ne_one (Nat.dvd_one.mp hd)
    · exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hqa)) (h q hq hd)

/-- The local residue constraints read off from one fixed word. A test
masked by a smaller prime contributes no constraint at all. -/
def Allows (D n p r : ℕ) : Prop :=
  ∀ a, 1 ≤ a → a ≤ D → p ≤ a → Clear n a p →
    (a ≡ n [MOD p] ↔ a ≡ r [MOD p])

private theorem clear_step {a n p : ℕ} :
    Clear n a (p + 1) ↔ Clear n a p ∧ (p.Prime → ¬ a ≡ n [MOD p]) := by
  constructor
  · intro h
    exact ⟨fun q hq => h q (by omega), h p (by omega)⟩
  · rintro ⟨h, hp⟩ q hq
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hlt | rfl
    · exact h q hlt
    · exact hp

theorem sameWord_iff {D n m : ℕ} :
    SameWord D n m ↔ ∀ p ≤ D, p.Prime → Allows D n p m := by
  constructor
  · intro h p _ hp a ha had hpa hc
    have hc' := (h a ha had p (by omega)).mp hc
    have e := h a ha had (p+1) (by omega)
    simpa only [clear_step, hc, hc', hp, true_implies, true_and, not_iff_not] using e
  · intro h a ha had p
    induction p with
    | zero => exact fun _ => iff_of_true (fun _ hq => by omega) (fun _ hq => by omega)
    | succ p ih =>
      intro hpa
      rw [clear_step, clear_step, ← ih (by omega)]
      apply and_congr_right
      intro hc
      exact forall_congr' fun hp =>
        not_congr (h p (by omega) hp a ha had (by omega) hc)

private theorem crt_late (D L : ℕ) (r : ℕ → ℕ) :
    ∃ m > L, ∀ p ≤ D, p.Prime → m ≡ r p [MOD p] := by
  let P := (range (D+1)).filter Nat.Prime
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset r (fun p => p) P
    (fun p h => (hp p h).ne_zero)
    (fun p h q k hne => (Nat.coprime_primes (hp p h) (hp q k)).mpr hne)
  let M := ∏ p ∈ P, p
  have hpos : 0 < M := prod_pos fun p h => (hp p h).pos
  refine ⟨b + M * (L+1), ?_, ?_⟩
  · have hh := Nat.mul_le_mul_right (L+1) (show 1 ≤ M from hpos)
    omega
  · intro p hpd hpr
    have h : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hpr⟩
    have hd : p ∣ M := dvd_prod_of_mem (fun p => p) h
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hd (L+1))).trans (hb p h)

/-- Every simultaneous choice of locally allowed residues occurs arbitrarily
late, with the *entire* least-blocker word unchanged. -/
theorem realize_word {D n : ℕ} (L : ℕ) (r : ℕ → ℕ)
    (hr : ∀ p ≤ D, p.Prime → Allows D n p (r p)) :
    ∃ m > L, SameWord D n m ∧ ∀ p ≤ D, p.Prime → m ≡ r p [MOD p] := by
  obtain ⟨m, hm, he⟩ := crt_late D L r
  refine ⟨m, hm, sameWord_iff.mpr ?_, he⟩
  intro p hpd hp a ha had hpa hc
  rw [hr p hpd hp a ha had hpa hc]
  exact ⟨fun h => h.trans (he p hpd hp).symm, fun h => h.trans (he p hpd hp)⟩

/-- One visible occurrence determines the entire residue at p. -/
def Visible (D n p : ℕ) : Prop :=
  p.Prime ∧ ∃ a, 1 ≤ a ∧ a ≤ D ∧ p ≤ a ∧ Clear n a p ∧ a ≡ n [MOD p]

theorem visible_product {D n m : ℕ} (h : SameWord D n m)
    (S : Finset ℕ) (hv : ∀ p ∈ S, Visible D n p) :
    n ≡ m [MOD ∏ p ∈ S, p] := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact Nat.modEq_one
  | @insert p S hnot ih =>
    rw [prod_insert hnot]
    obtain ⟨hp,a,ha,had,hpa,hc,he⟩ := hv p (mem_insert_self _ _)
    have hs : ∀ q ∈ S, Visible D n q := fun q hq => hv q (mem_insert_of_mem hq)
    have co : p.Coprime (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hs q hq).1).mpr (fun e => hnot (e.symm ▸ hq))
    apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    exact ⟨he.symm.trans ((sameWord_iff.mp h p (hpa.trans had) hp a ha had hpa hc).mp he),
      ih hs⟩

theorem bounded_recovery {D n m : ℕ} (h : SameWord D n m)
    (S : Finset ℕ) (hv : ∀ p ∈ S, Visible D n p)
    (hn : n < ∏ p ∈ S, p) (hm : m < ∏ p ∈ S, p) : n = m :=
  (visible_product h S hv).eq_of_lt_of_lt hn hm

/-- Up to K², arbitrary sparse sets of prime offsets above K can be
prescribed exactly. Even the full prime residues through K stay fixed. -/
theorem prescribe {K D : ℕ} (hD : D ≤ K ^ 2) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ K < p ∧ p ≤ D) (hc : S.card ≤ K) (L : ℕ) :
    ∃ n > max L D, (∀ p ≤ K, p.Prime → p ∣ n) ∧
      ∀ a, 1 ≤ a → a ≤ D → (Rough (n - a) a ↔ a = 1 ∨ a ∈ S) := by
  have chooseR (q : ℕ) : ∃ r : ℕ, (q ∉ S → r = 0) ∧
      (q ∈ S → ∀ a ∈ S, ¬ a ≡ r [MOD q]) := by
    by_cases hq : q ∈ S
    · have hlt : (S.image (fun a => a % q)).card < (range q).card := by
        rw [card_range]
        exact lt_of_le_of_lt card_image_le (hc.trans_lt (hs q hq).2.1)
      obtain ⟨r, hr, hnr⟩ := exists_mem_notMem_of_card_lt_card hlt
      refine ⟨r, fun h => (h hq).elim, fun _ a ha he => hnr (mem_image.mpr ⟨a, ha, ?_⟩)⟩
      exact (show a % q = r % q from he).trans (Nat.mod_eq_of_lt (mem_range.mp hr))
    · exact ⟨0, fun _ => rfl, fun h => (hq h).elim⟩
  choose r hzero havoid using chooseR
  obtain ⟨n, hn, hnmod⟩ := crt_late (max D K) (max L D) r
  have hd (q : ℕ) (hqd : q ≤ max D K) (hp : q.Prime) (hq : q ∉ S) : q ∣ n := by
    have e := hnmod q hqd hp
    rw [hzero q hq] at e
    exact Nat.modEq_zero_iff_dvd.mp e
  have hsmall (q : ℕ) (hq : q ≤ K) (hp : q.Prime) : q ∣ n :=
    hd q (by omega) hp (fun h => (hs q h).2.1.not_ge hq)
  refine ⟨n, hn, hsmall, ?_⟩
  intro a ha had
  rw [← clear_iff_rough (by omega : a ≤ n)]
  constructor
  · intro h
    by_cases he : a = 1
    · exact Or.inl he
    right
    by_contra hnot
    have hp := Nat.minFac_prime he
    have hf := Nat.minFac_dvd a
    have hfa := Nat.le_of_dvd ha hf
    have hnq : a.minFac ∉ S := by
      intro hmem
      have hbig := (hs _ hmem).2.1
      by_cases hap : a.Prime
      · rw [hap.minFac_eq] at hmem
        exact hnot hmem
      · have he' := Nat.minFac_sq_le_self ha hap
        nlinarith
    exact h _ (by omega) hp (hf.modEq_zero_nat.trans (hd _ (by omega) hp hnq).modEq_zero_nat.symm)
  · intro h q hqa hp he
    rcases h with rfl | hm
    · have := hp.two_le
      omega
    by_cases hq : q ∈ S
    · exact havoid q hq a hm (he.trans (hnmod q (by omega) hp))
    · have hdiv := Nat.modEq_zero_iff_dvd.mp (he.trans (hd q (by omega) hp hq).modEq_zero_nat)
      exact hq (((Nat.prime_dvd_prime_iff_eq hp (hs a hm).1).mp hdiv).symm ▸ hm)

/-! A finite-rank proof of the Jacobsthal bound. -/

private theorem modes {ι : Type} (s : Finset ι) (z c : ι → ℂ)
    (h : ∀ i : ℕ, i < s.card → ∑ j ∈ s, c j * z j ^ i = 0) :
    ∀ i : ℕ, ∑ j ∈ s, c j * z j ^ i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    have step (i : ℕ) :
        (∑ j ∈ s, (c j * (z j - z a)) * z j ^ i) =
          (∑ j ∈ insert a s, c j * z j ^ (i+1)) -
          z a * (∑ j ∈ insert a s, c j * z j ^ i) := by
      rw [sum_insert ha, sum_insert ha, mul_add, mul_sum,
        show c a * z a ^ (i+1) = z a * (c a * z a ^ i) by ring,
        add_sub_add_left_eq_sub, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    have recu := ih (fun j => c j * (z j - z a)) (by
      intro i hi
      rw [step, h (i+1) (by rw [card_insert_of_notMem ha]; omega),
        h i (by rw [card_insert_of_notMem ha]; omega), mul_zero, sub_zero])
    intro i
    induction i with
    | zero => exact h 0 (by rw [card_insert_of_notMem ha]; omega)
    | succ i hi =>
      have e := recu i
      rw [step, hi, mul_zero, sub_zero] at e
      exact e

/-- A coprime progression hits a unit within 2^ω(M) trials.
No estimate on a prime counting function is used. -/
theorem unit_progression (b p M : ℕ) (hp : 0 < p) (hM : 0 < M) (hc : p.Coprime M) :
    ∃ i < 2 ^ M.primeFactors.card, (b + p * i).Coprime M := by
  let z : ℕ → ℂ := fun q => Complex.exp (2 * ↑Real.pi * Complex.I / ↑q)
  let s := M.primeFactors
  let f : ℕ → ℂ := fun i => ∏ q ∈ s, (1 - z q ^ (b + p * i))
  have unit (i : ℕ) : f i ≠ 0 ↔ (b + p * i).Coprime M := by
    change (∏ q ∈ s, (1 - z q ^ (b + p * i))) ≠ 0 ↔ _
    rw [Finset.prod_ne_zero_iff]
    constructor
    · intro h
      apply Nat.coprime_of_dvd'
      intro q hq h1 h2
      have he : z q ^ (b + p * i) = 1 :=
        ((Complex.isPrimitiveRoot_exp q hq.ne_zero).pow_eq_one_iff_dvd _).mpr h1
      exact (h q (hq.mem_primeFactors h2 hM.ne') (sub_eq_zero.mpr he.symm)).elim
    · intro hu q hq he
      obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hq
      have hdiv := ((Complex.isPrimitiveRoot_exp q hpr.ne_zero).pow_eq_one_iff_dvd
        (b + p * i)).mp (sub_eq_zero.mp he).symm
      exact (hpr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hu.symm)) hdiv
  let c : Finset ℕ → ℂ := fun t => (-1) ^ t.card * ∏ q ∈ t, z q ^ b
  let w : Finset ℕ → ℂ := fun t => ∏ q ∈ t, z q ^ p
  have expand (i : ℕ) : f i = ∑ t ∈ s.powerset, c t * w t ^ i := by
    unfold f
    rw [Finset.prod_sub (fun _ => (1 : ℂ)) (fun q => z q ^ (b + p*i)) s]
    apply sum_congr rfl
    intro t _
    simp only [c, w, prod_const_one, mul_one, pow_add, pow_mul, prod_mul_distrib,
      prod_pow, mul_assoc]
  by_contra! h
  have hz := modes s.powerset w c (by
    intro i hi
    rw [card_powerset] at hi
    rw [← expand]
    exact not_ne_iff.mp (mt (unit i).mp (h i hi)))
  obtain ⟨x, hx, hy⟩ := Nat.chineseRemainder hc b 1
  let y := x + p * M * b
  have hb : b ≤ y := by
    have hi := Nat.mul_le_mul_right b (show 1 ≤ p * M from Nat.mul_pos hp hM)
    unfold y
    omega
  have he : b ≡ y [MOD p] :=
    hx.symm.trans (Nat.add_modEq_left_iff.mpr
      (dvd_mul_of_dvd_left (dvd_mul_right p M) b)).symm
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_exists_eq_add hb).mp he
  have hu : y ≡ 1 [MOD M] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left M p) b)).trans hy
  have hyu : y.Coprime M := by
    apply Nat.coprime_of_dvd'
    intro q _ hq hd
    exact Nat.modEq_zero_iff_dvd.mp ((hu.of_dvd hd).symm.trans hq.modEq_zero_nat)
  rw [hi] at hyu
  exact (unit i).mpr hyu ((expand i).trans (hz i))

/-- Only the offset and its absolute parent survive. Prime labels,
unblocked offsets and edges with prime larger than P are discarded. -/
def Edge (P n a r : ℕ) : Prop :=
  ∃ p ≤ P, p.Prime ∧ p ≤ a ∧ Clear n a p ∧ a ≡ n [MOD p] ∧ r = n % p

theorem edge_sound {P n a r : ℕ} (ha : a < n) (he : Edge P n a r) :
    ¬ (n - a).Coprime (n - r) := by
  obtain ⟨p, _, hp, _, _, h, rfl⟩ := he
  have hd := (Nat.modEq_iff_dvd' ha.le).mp h
  have hr := (Nat.mod_modEq n p).dvd'
  intro co
  exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd co)) hr

/-- A short interval of *unlabelled* edges rules out a different endpoint.
Here p is the first prime separating the endpoints. -/
theorem separate_band {n x L U p : ℕ} (hlu : p ≤ L) (hux : U < x)
    (hp : p.Prime) (hne : ¬ n ≡ x [MOD p])
    (hsmall : ∀ q < p, q.Prime → n ≡ x [MOD q])
    (hlen : L + p * 2 ^ ((n - x + (x - n)) * (x - n % p)).primeFactors.card ≤ U + 1) :
    ∃ a ∈ Icc L U, Edge p n a (n % p) ∧ (x - a).Coprime (x - n % p) := by
  let r := n % p
  let d := n - x + (x - n)
  let M := d * (x - r)
  let T := 2 ^ M.primeFactors.card
  have ht : 0 < T := by unfold T; positivity
  change L + p * T ≤ U + 1 at hlen
  have hpt := Nat.mul_le_mul_left p (show 1 ≤ T from ht)
  have hpr := hp.pos
  have hr : r < p := Nat.mod_lt n hp.pos
  have hru : r ≤ U := by omega
  have her : r ≡ n [MOD p] := Nat.mod_modEq n p
  have nd : n ≠ x := by intro e; subst x; exact hne (Nat.ModEq.refl _)
  have hm : 0 < M := Nat.mul_pos (by unfold d; omega) (by omega)
  have cp : p.Coprime M := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp hd with he | he
    · apply hne
      unfold d at he
      rcases le_total n x with h | h
      · rw [Nat.sub_eq_zero_of_le h, zero_add] at he
        exact (Nat.modEq_iff_dvd' h).mpr he
      · rw [Nat.sub_eq_zero_of_le h, add_zero] at he
        exact ((Nat.modEq_iff_dvd' h).mpr he).symm
    · exact hne (her.symm.trans ((Nat.modEq_iff_dvd' (show r ≤ x by omega)).mpr he))
  let B := U - (U - r) % p
  have rem := Nat.mod_lt (U - r) hpr
  have hb : B ≤ U := Nat.sub_le _ _
  have hlow : U < B + p := by unfold B; omega
  have be : r ≡ B [MOD p] := by
    have e := Nat.mod_add_div (U-r) p
    rw [show B = r + p * ((U - r) / p) by unfold B; omega]
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).symm
  obtain ⟨i, hi, hiu⟩ := unit_progression (x - B) p M hpr hm cp
  change i < T at hi
  have hi' := Nat.mul_le_mul_left p (show i + 1 ≤ T from hi)
  rw [Nat.mul_add, Nat.mul_one] at hi'
  let a := B - p * i
  have ha : L ≤ a := by unfold a; omega
  have hau : a ≤ U := (Nat.sub_le _ _).trans hb
  have ae : a ≡ n [MOD p] := by
    have e : B = a + p * i := by unfold a; omega
    have ea : a ≡ B [MOD p] := by
      rw [e]
      exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).symm
    exact ea.trans (be.symm.trans her)
  have co : (x - a).Coprime M := by
    rw [show x - a = x - B + p * i by unfold a; omega]
    exact hiu
  refine ⟨a, mem_Icc.mpr ⟨ha,hau⟩, ⟨p, le_rfl, hp, hlu.trans ha, ?_, ae, rfl⟩,
    Nat.Coprime.of_dvd_right (dvd_mul_left (x-r) d) co⟩
  intro q hq hprime eq
  have e := hsmall q hq hprime
  have hd : q ∣ d := Nat.dvd_add e.symm.dvd' e.dvd'
  have hx := (eq.trans e).dvd'
  exact (hprime.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hx co))
    (dvd_mul_of_dvd_left hd _)

/-! Charge information to surviving offsets, with the endpoint held fixed. -/

private def light (W : Finset ℕ) (k : ℕ) :=
  W.powerset.filter fun t => t.card ≤ k

private theorem light_bound (W : Finset ℕ) (k : ℕ) :
    (light W k).card ≤ (W.card + 1) ^ k := by
  induction k with
  | zero =>
    have h : light W 0 ⊆ {∅} := by
      intro t ht
      exact mem_singleton.mpr (card_eq_zero.mp
        (Nat.eq_zero_of_le_zero (mem_filter.mp ht).2))
    simpa using card_le_card h
  | succ k ih =>
    let A := (W ×ˢ light W k).image fun x => insert x.1 x.2
    have sub : light W (k+1) ⊆ A ∪ light W k := by
      intro t ht
      obtain ⟨hs,hc⟩ := mem_filter.mp ht
      have htw := mem_powerset.mp hs
      by_cases he : t = ∅
      · exact mem_union_right _ (mem_filter.mpr ⟨hs, by simp [he]⟩)
      obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr he
      have htk : t.erase a ∈ light W k := mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans htw), by
          rw [card_erase_of_mem ha]; omega⟩
      exact mem_union_left _ (mem_image.mpr ⟨(a, t.erase a),
        mem_product.mpr ⟨htw ha, htk⟩, insert_erase ha⟩)
    have hA : A.card ≤ W.card * (light W k).card :=
      card_image_le.trans (le_of_eq (card_product _ _))
    calc
      _ ≤ A.card + (light W k).card := (card_le_card sub).trans (card_union_le _ _)
      _ ≤ W.card * (light W k).card + (light W k).card := Nat.add_le_add_right hA _
      _ = (light W k).card * (W.card+1) := by ring
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

/-- S consists of translates m, as in roughSet. The probed support is
{n-m : m ∈ S} + h, with no recomputation of roughness at n+h. -/
def word (n : ℕ) (S W : Finset ℕ) (h : ℕ) : Finset ℕ :=
  W.filter fun a => h ≤ a ∧ a - h ≤ n ∧ n - (a - h) ∈ S

/-- No assumptions on the structure of the bitmap. H is any set of
shifts the same nonadaptive probe set W can distinguish. -/
theorem sparse_charge (n k : ℕ) (S W H : Finset ℕ)
    (hinj : Set.InjOn (word n S W) H) :
    (k+1) * (H.card - (W.card+1)^k) ≤ W.card * S.card := by
  classical
  let J := H.filter fun h => (word n S W h).card ≤ k
  have hJ : J.card ≤ (W.card+1)^k := by
    apply le_trans _ (light_bound W k)
    apply card_le_card_of_injOn (word n S W)
    · intro h hh
      exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), (mem_filter.mp hh).2⟩
    · exact hinj.mono (show (J : Set ℕ) ⊆ H from filter_subset _ _)
  have hc : H.card - (W.card+1)^k ≤ (H \ J).card := by
    have hx := card_sdiff_add_card_eq_card (show J ⊆ H from filter_subset _ _)
    omega
  let test (a h : ℕ) := h ≤ a ∧ a - h ≤ n ∧ n - (a - h) ∈ S
  have hcol (a : ℕ) : ((H \ J).filter (test a)).card ≤ S.card := by
    apply card_le_card_of_injOn (fun h => n - (a - h))
    · exact fun _ hh => (mem_filter.mp hh).2.2.2
    · intro i hi j hj he
      have hi' : test a i := (mem_filter.mp hi).2
      have hj' : test a j := (mem_filter.mp hj).2
      unfold test at hi' hj'
      change n - (a - i) = n - (a - j) at he
      omega
  calc
    _ ≤ (k+1) * (H \ J).card := Nat.mul_le_mul_left _ hc
    _ = ∑ _h ∈ H \ J, (k+1) := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ h ∈ H \ J, (word n S W h).card := by
      apply sum_le_sum
      intro h hh
      obtain ⟨hm,hnot⟩ := mem_sdiff.mp hh
      exact Nat.lt_of_not_ge fun he => hnot (mem_filter.mpr ⟨hm, he⟩)
    _ = ∑ h ∈ H \ J, ∑ a ∈ W, if test a h then 1 else 0 := by
      apply sum_congr rfl
      intro h _
      rw [← sum_filter]
      simp [test, word]
    _ = ∑ a ∈ W, ((H \ J).filter (test a)).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [← sum_filter]
      simp
    _ ≤ ∑ _a ∈ W, S.card := sum_le_sum fun a _ => hcol a
    _ = _ := by simp

/-- The information lower bound in units of reciprocal mass. -/
noncomputable def score (k T : ℕ) (W H : Finset ℕ) : ℝ :=
  (((k+1) * (H.card - (W.card+1)^k) : ℕ) : ℝ) / ((W.card : ℝ) * T)

theorem score_le_weight {n k T : ℕ} {S W H : Finset ℕ}
    (hw : W.Nonempty) (ht : 0 < T) (hs : ∀ m ∈ S, m < n ∧ n-m ≤ T)
    (hinj : Set.InjOn (word n S W) H) :
    score k T W H ≤ weight n S := by
  have hw' := card_pos.mpr hw
  calc
    _ ≤ (S.card : ℝ) / T := by
      unfold score
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h : (((k+1) * (H.card - (W.card+1)^k) : ℕ) : ℝ) ≤
          (W.card : ℝ) * S.card := by exact_mod_cast sparse_charge n k S W H hinj
      exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ T)).trans_eq (by ring)
    _ = ∑ _m ∈ S, (1:ℝ) / T := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ weight n S := by
      apply sum_le_sum
      intro m hm
      obtain ⟨h1,h2⟩ := hs m hm
      exact one_div_le_one_div_of_le (by exact_mod_cast Nat.sub_pos_of_lt h1)
        (by exact_mod_cast h2)

structure Packet (n : ℕ) where
  S : Finset ℕ
  W : Finset ℕ
  H : Finset ℕ
  k : ℕ
  Y : ℕ
  scale : ∃ j : ℕ, 2 ≤ j ∧ Y = 2 ^ j
  complete : 2 * Y ≤ n
  bitmap : S = (roughSet n).filter (fun m => Y ≤ n - m ∧ n - m < 2 * Y)
  columns : W ⊆ Ico Y (3 * Y)
  shifts : H ⊆ range Y
  many : Y ≤ 2 * H.card
  probes : W.Nonempty
  decode : Set.InjOn (word n S W) H

private theorem Packet.support {n : ℕ} (i : Packet n) : i.S ⊆ roughSet n := by
  rw [i.bitmap]
  exact filter_subset _ _

private theorem Packet.bound {n : ℕ} (i : Packet n) :
    score i.k (2*i.Y) i.W i.H ≤ weight n i.S := by
  classical
  refine score_le_weight i.probes ?_ ?_ i.decode
  · obtain ⟨j, _, hj⟩ := i.scale
    rw [hj]
    positivity
  · intro m hm
    have hs : m ∈ roughSet n := i.support hm
    rw [i.bitmap] at hm
    unfold roughSet at hs
    exact ⟨(mem_Ico.mp (mem_filter.mp hs).1).2, (mem_filter.mp hm).2.2.le⟩

theorem packet_bound {n : ℕ} (F : Finset (Packet n))
    (hd : Set.PairwiseDisjoint (F : Set (Packet n)) Packet.S) :
    ∑ i ∈ F, score i.k (2*i.Y) i.W i.H ≤ ProblemSpec.forcedWeight n := by
  classical
  calc
    _ ≤ ∑ i ∈ F, weight n i.S :=
      sum_le_sum fun i _ => i.bound
    _ = weight n (F.biUnion Packet.S) := by
      unfold weight
      rw [sum_biUnion hd]
    _ ≤ ProblemSpec.forcedWeight n := by
      unfold ProblemSpec.forcedWeight weight
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hm
        exact i.support hi
      · intros; positivity

/-- Explicit remaining premise at the repository's pointwise quantifiers. -/
theorem rough_of_decoding (h : ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K,
    ∃ F : Finset (Packet n), Set.PairwiseDisjoint (F : Set (Packet n)) Packet.S ∧
      C < ∑ i ∈ F, score i.k (2*i.Y) i.W i.H) : ProblemSpec.RoughDiverges true := by
  intro C
  obtain ⟨K,hK⟩ := h C
  refine ⟨K, ?_⟩
  intro n hn _ _
  obtain ⟨F, hd, hF⟩ := hK n hn
  exact hF.trans_le (packet_bound F hd)

#print axioms clear_iff_rough
#print axioms sameWord_iff
#print axioms realize_word
#print axioms visible_product
#print axioms bounded_recovery
#print axioms prescribe
#print axioms unit_progression
#print axioms edge_sound
#print axioms separate_band
#print axioms sparse_charge
#print axioms score_le_weight
#print axioms packet_bound
#print axioms rough_of_decoding

end Erdos460.Recovery
