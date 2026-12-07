module
public import Finite

@[expose] public section
open scoped BigOperators
namespace Erdos460

/-- A blocking prime is already used by an earlier selected positive
offset, or by the optional initial zero offset. -/
def BlockingPair (b : Bool) (n : ℕ) (A : Finset ℕ) (a p d : ℕ) : Prop :=
  a < d ∧ ((a = 0 ∧ b = true) ∨ (0 < a ∧ n-a ∈ A)) ∧
    p.Prime ∧ p ∣ n-a ∧ p ∣ n-d ∧ p ∣ d-a

/-- A rejected positive offset has a concrete earlier prime blocker. -/
theorem rejected_offset_blocker {b : Bool} {n d : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hd : 0 < d) (hdn : d < n)
    (hnot : n-d ∉ A) :
    ∃ a p : ℕ, BlockingPair b n A a p d := by
  classical
  by_contra hnone
  apply hnot
  have hm : n-d ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr (by omega)
  apply hG.2.2 (n-d) hm
  · intro hb
    by_contra hc
    obtain ⟨p,hp,hpm,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpd := Nat.dvd_sub hpn hpm
    rw [show n-(n-d)=d by omega] at hpd
    apply hnone
    exact ⟨0,p,hd,Or.inl ⟨rfl,hb⟩,hp,by simpa using hpn,hpm,by simpa using hpd⟩
  · intro m hm hlt
    by_contra hc
    obtain ⟨p,hp,hpd,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmi := Finset.mem_Ico.mp (hG.1.1 hm)
    let a := n-m
    have ha : 0 < a := by dsimp [a]; omega
    have had : a < d := by dsimp [a]; omega
    have ham : n-a=m := by dsimp [a]; omega
    have hgap : m-(n-d)=d-a := by dsimp [a]; omega
    have hpgap := Nat.dvd_sub hpm hpd
    rw [hgap] at hpgap
    exact hnone ⟨a,p,had,Or.inr ⟨ha,by simpa only [ham] using hm⟩,
      hp,by simpa only [ham] using hpm,hpd,hpgap⟩

/-- The blocking prime must be no larger than the positive offset gap. -/
theorem blocker_prime_le_gap {b : Bool} {n a p d : ℕ} {A : Finset ℕ}
    (h : BlockingPair b n A a p d) : p ≤ d-a := by
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt h.1) h.2.2.2.2.2

/-- If a relaxed-rough candidate is rejected, the blocking prime is
strictly above the relaxed cutoff. This is the finite bridge to the
classical lower-bound sieve at cutoffs smaller than the interval. -/
theorem relaxed_rejection_blocker {b : Bool} {n d y : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hd : 0 < d) (hdn : d < n)
    (hnot : n-d ∉ A) (hr : Rough (n-d) y) :
    ∃ a p : ℕ, BlockingPair b n A a p d ∧ y < p ∧ p ≤ d-a := by
  obtain ⟨a,p,h⟩ := rejected_offset_blocker hG hd hdn hnot
  have hp := h.2.2.1
  have hpd := h.2.2.2.2.1
  have hy : y < p := by
    rcases hr with h1 | hrough
    · exact (hp.not_dvd_one (by simpa [h1] using hpd)).elim
    · exact hrough p hp hpd
  exact ⟨a,p,h,hy,blocker_prime_le_gap h⟩

/-- A prime acquired by a selected offset a cannot block any earlier
hit of that same prime. Each earlier hit was rejected by a different,
already acquired prime. This supplies a causal constraint beyond an
arbitrary collection of forbidden congruence classes. -/
theorem delayed_prime_requires_distinct_blocker {b : Bool} {n a d p : ℕ}
    {A : Finset ℕ} (hG : Greedy b n A) (ha : a < n)
    (hsel : n-a ∈ A) (hp : p.Prime) (hpa : p ∣ n-a)
    (hd : 0 < d) (hda : d < a) (hpd : p ∣ n-d) :
    ∃ e q : ℕ, BlockingPair b n A e q d ∧ q ≠ p := by
  have hdn := hda.trans ha
  have hnot : n-d ∉ A := by
    intro hs
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpd,hpa⟩)
      (hG.1.2 hs hsel (by omega))
  obtain ⟨e,q,hq⟩ := rejected_offset_blocker hG hd hdn hnot
  refine ⟨e,q,hq,?_⟩
  intro heq
  subst q
  rcases hq.2.1 with ⟨he,hb⟩ | ⟨he,hmem⟩
  · have hpn : p ∣ n := by simpa [he] using hq.2.2.2.1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,hpn⟩)
      (hG.2.1 (n-a) hsel hb)
  · have hea : e < a := hq.1.trans hda
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,hq.2.2.2.1⟩)
      (hG.1.2 hsel hmem (by omega))

/-- Moving the input to the right cannot create a new rough translate
below the old endpoint: its old offset was even rougher. -/
theorem rough_tail_shift_down {n h d : ℕ} (hhd : h < d)
    (hd : d < n+h) (hr : Rough (n+h-d) d) :
    Rough (n-(d-h)) (d-h) := by
  have heq : n-(d-h)=n+h-d := by omega
  rw [heq]
  rcases hr with hm | hm
  · exact Or.inl hm
  · exact Or.inr (fun p hp hpm ↦ (Nat.sub_le d h).trans_lt (hm p hp hpm))

/-- Arithmetic height bounds the logarithmic budget of distinct prime
factors of a positive translate. -/
theorem prime_log_budget (m : ℕ) (hm : 0 < m) :
    (∑ p ∈ m.primeFactors, Real.log (p:ℝ)) ≤ Real.log (m:ℝ) := by
  have hp : ∀ p ∈ m.primeFactors, Nat.Prime p :=
    fun p h ↦ Nat.prime_of_mem_primeFactors h
  have hpos : 0 < ∏ p ∈ m.primeFactors, (p:ℝ) := by
    apply Finset.prod_pos
    intro p h
    exact_mod_cast (hp p h).pos
  have hleNat := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have hle : (∏ p ∈ m.primeFactors, (p:ℝ)) ≤ (m:ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hleNat
  have hlog := Real.log_le_log hpos hle
  rw [Real.log_prod (fun p h ↦ by exact_mod_cast (hp p h).ne_zero)] at hlog
  exact hlog

/-- Weighted prime budget in the high-prime/early-offset regime.
The logarithmic capacity of primes p≥aQ is at most log(m)/(aQ).
No distribution of prime factors is assumed. -/
theorem large_ratio_prime_budget {m : ℕ} (hm : 0 < m)
    (P : Finset ℕ) (hP : P ⊆ m.primeFactors)
    (a Q : ℝ) (ha : 0 < a) (hQ : 0 < Q)
    (hmin : ∀ p ∈ P, a*Q ≤ (p:ℝ)) :
    (∑ p ∈ P, Real.log (p:ℝ)/(p:ℝ)) ≤ Real.log (m:ℝ)/(a*Q) := by
  have hp : ∀ p ∈ m.primeFactors, 0 ≤ Real.log (p:ℝ) := by
    intro p h
    exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_le)
  calc
    (∑ p ∈ P, Real.log (p:ℝ)/(p:ℝ)) ≤
        ∑ p ∈ P, Real.log (p:ℝ)/(a*Q) := by
      apply Finset.sum_le_sum
      intro p h
      exact div_le_div_of_nonneg_left (hp p (hP h)) (mul_pos ha hQ) (hmin p h)
    _ = (∑ p ∈ P, Real.log (p:ℝ))/(a*Q) := by rw [Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right
      ((Finset.sum_le_sum_of_subset_of_nonneg hP (fun p h _ ↦ hp p h)).trans
        (prime_log_budget m hm)) (mul_pos ha hQ).le

/-- Abstract finite charging inequality, useful when each rejected
candidate is assigned to one blocker and every fiber has bounded cost. -/
theorem finite_charge_bound {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β)
    (w : α → ℝ) (c : β → ℝ)
    (hmap : ∀ i ∈ S, f i ∈ T)
    (hcap : ∀ j ∈ T, (∑ i ∈ S.filter (fun i ↦ f i=j), w i) ≤ c j) :
    (∑ i ∈ S, w i) ≤ ∑ j ∈ T, c j := by
  calc
    (∑ i ∈ S, w i) = ∑ j ∈ T, ∑ i ∈ S.filter (fun i ↦ f i=j), w i :=
      (Finset.sum_fiberwise_of_maps_to hmap w).symm
    _ ≤ _ := Finset.sum_le_sum hcap


/-- If a prime p is acquired at a, an earlier p-hit with a rough
cofactor needs a different prime q above the cofactor cutoff. -/
theorem delayed_cofactor_blocker {b : Bool} {n a d p v z : ℕ}
    {A : Finset ℕ} (hG : Greedy b n A) (ha : a < n)
    (hsel : n-a ∈ A) (hp : p.Prime) (hpa : p ∣ n-a)
    (hd : 0 < d) (hda : d < a) (hv : n-d=p*v) (hr : Rough v z) :
    ∃ e q : ℕ, BlockingPair b n A e q d ∧ q ≠ p ∧ q ∣ v ∧ z < q := by
  have hpd : p ∣ n-d := by rw [hv]; exact dvd_mul_right p v
  obtain ⟨e,q,hq,hne⟩ := delayed_prime_requires_distinct_blocker
    hG ha hsel hp hpa hd hda hpd
  have hqp := hq.2.2.1
  have hqv : q ∣ v := by
    have hdiv := hq.2.2.2.2.1
    rw [hv] at hdiv
    rcases hqp.dvd_mul.mp hdiv with h | h
    · exact (hne ((hp.dvd_iff_eq hqp.ne_one).mp h)).elim
    · exact h
  have hz : z < q := by
    rcases hr with h1 | hr
    · exact (hqp.not_dvd_one (by simpa [h1] using hqv)).elim
    · exact hr q hqp hqv
  exact ⟨e,q,hq,hne,hqv,hz⟩

/-- A fixed prime cannot divide two different members of an interval
of length less than that prime. This is the finite single-fiber bound
for quotient progression hits. -/
theorem same_prime_hit_spacing {q u v : ℕ} (hu : u < v)
    (hqu : q ∣ u) (hqv : q ∣ v) : q ≤ v-u := by
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hu) (Nat.dvd_sub hqv hqu)

/-- At most floor(L/q)+1 members of a length-L interval of consecutive
indices can have a fixed residue modulo q. The quotient index is
injective on the residue class. -/
theorem residue_fiber_card_le (S : Finset ℕ) (q r L : ℕ) (hq : 0 < q)
    (hS : ∀ k ∈ S, k ≤ L ∧ k % q = r) :
    S.card ≤ L/q+1 := by
  classical
  have hc : S.card ≤ (Finset.range (L/q+1)).card := by
    apply Finset.card_le_card_of_injOn (fun k : ℕ ↦ k/q)
    · intro k hk
      have h := (hS k hk).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h))
    · intro k hk l hl he
      have hk' := Nat.mod_add_div k q
      have hl' := Nat.mod_add_div l q
      have hkr := (hS k hk).2
      have hlr := (hS l hl).2
      have he' : k/q=l/q := he
      rw [hkr,he'] at hk'
      rw [hlr] at hl'
      omega
  simpa using hc

/-- Abstract finite covering capacity: a collection of residue classes
covering a subset of [0,L] must have combined reciprocal capacity
large enough for that subset. No analytic sieve input is assumed. -/
theorem residue_cover_capacity (S Q : Finset ℕ) (r : ℕ → ℕ) (L : ℕ)
    (hS : ∀ k ∈ S, k ≤ L)
    (hQ : ∀ q ∈ Q, 0 < q)
    (hcover : ∀ k ∈ S, ∃ q ∈ Q, k%q=r q) :
    S.card ≤ ∑ q ∈ Q, (L/q+1) := by
  classical
  have hex : ∀ k : S, ∃ q ∈ Q, k.val%q=r q :=
    fun k ↦ hcover k.val k.property
  choose f hf hfr using hex
  have hmap : ∀ k ∈ S.attach, f k ∈ Q := fun k _ ↦ hf k
  have hcard : S.attach.card = ∑ q ∈ Q, (S.attach.filter (fun k ↦ f k=q)).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  calc
    S.card = S.attach.card := by simp
    _ = _ := hcard
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      let T := S.attach.filter (fun k ↦ f k=q)
      let U := T.image (fun k : S ↦ k.val)
      have hInj : Set.InjOn (fun k : S ↦ k.val) T := fun _ _ _ _ h ↦ Subtype.ext h
      have hcU : U.card=T.card := Finset.card_image_of_injOn hInj
      rw [show (S.attach.filter (fun k ↦ f k=q)).card=T.card by rfl, ← hcU]
      apply residue_fiber_card_le U q (r q) L (hQ q hq)
      intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      have hjq := (Finset.mem_filter.mp hj).2
      exact ⟨hS j.val j.property,by simpa only [hjq] using hfr j⟩


end Erdos460
