import LockedWheel
import Mathlib.Tactic.NormNum.Prime

set_option warningAsError true

namespace Erdos460.HalfRough

/-- A row survives conditioning on simultaneous future selections T iff
it is coprime to every different target mark, at the SAME endpoint. -/
def TargetSafe (n : ℕ) (T : ℕ → Prop) (a : ℕ) : Prop :=
  ∀ t, T t → t ≠ a → Nat.Coprime (n-a) (n-t)

def MaskedGreedy (n : ℕ) (T M : ℕ → Prop) : Prop :=
  ∀ a, M a ↔ 0 < a ∧ a < n ∧ TargetSafe n T a ∧
    ∀ b < a, Active true M b → Nat.Coprime (n-a) (n-b)

/-- The mask does not prescribe a feasible packing: it has its own
chronological scan, constructed by well-founded recursion. -/
noncomputable def maskedBit (n : ℕ) (T : ℕ → Prop) : ℕ → Prop :=
  WellFounded.fix Nat.lt_wfRel.wf fun a prev =>
    0 < a ∧ a < n ∧ TargetSafe n T a ∧
      ∀ b, ∀ hb : b < a, (prev b hb ∨ b = 0) → Nat.Coprime (n-a) (n-b)

theorem maskedBit_spec (n : ℕ) (T : ℕ → Prop) :
    MaskedGreedy n T (maskedBit n T) := by
  intro a
  conv_lhs => unfold maskedBit; rw [WellFounded.fix_eq]
  simp [Active, maskedBit]

/-- A target hypothesis has its own strict range, anchor and pairwise
conditions; none of these is inferred from relaxed feasibility. -/
def ValidTargets (n D : ℕ) (T : ℕ → Prop) : Prop :=
  ∀ t, T t → 0 < t ∧ t < n ∧ t ≤ D ∧ Nat.Coprime (n-t) n ∧ TargetSafe n T t

def Paid (n : ℕ) (M : ℕ → Prop) (a : ℕ) : Prop :=
  ∃ b < a, Active true M b ∧ ¬ Nat.Coprime (n-a) (n-b)

def DebtsCovered (n D : ℕ) (T M : ℕ → Prop) : Prop :=
  ∀ a, 0 < a → a < n → a ≤ D → ¬ TargetSafe n T a → Paid n M a

theorem actual_selected_safe {n : ℕ} {B T : ℕ → Prop}
    (hG : Greedy true n B) (hT : ∀ t, T t → B t)
    {a : ℕ} (ha : B a) : TargetSafe n T a := by
  intro t ht hne
  rcases lt_trichotomy t a with h | h | h
  · exact ((hG a).mp ha).2.2 t h (Or.inl (hT t ht))
  · exact False.elim (hne h)
  · exact (((hG t).mp (hT t ht)).2.2 a h (Or.inl ha)).symm

private theorem active_congr {B M : ℕ → Prop} {b : ℕ} (h : B b ↔ M b) :
    Active true B b ↔ Active true M b := by
  unfold Active
  rw [h]

theorem masked_agreement_of_targets {n D : ℕ} {B M T : ℕ → Prop}
    (hG : Greedy true n B) (hM : MaskedGreedy n T M)
    (hT : ∀ t, T t → B t) :
    ∀ a, a ≤ D → (B a ↔ M a) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro haD
    constructor
    · intro hB
      obtain ⟨ha,han,hc⟩ := (hG a).mp hB
      refine (hM a).mpr ⟨ha,han,actual_selected_safe hG hT hB,?_⟩
      intro b hb hactive
      exact hc b hb ((active_congr (ih b hb (by omega))).mpr hactive)
    · intro hMb
      obtain ⟨ha,han,_,hc⟩ := (hM a).mp hMb
      refine (hG a).mpr ⟨ha,han,?_⟩
      intro b hb hactive
      exact hc b hb ((active_congr (ih b hb (by omega))).mp hactive)

theorem masked_agreement_of_debts {n D : ℕ} {B M T : ℕ → Prop}
    (hG : Greedy true n B) (hM : MaskedGreedy n T M)
    (hpaid : DebtsCovered n D T M) :
    ∀ a, a ≤ D → (B a ↔ M a) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro haD
    constructor
    · intro hB
      obtain ⟨ha,han,hc⟩ := (hG a).mp hB
      have hs : TargetSafe n T a := by
        by_contra hnot
        obtain ⟨b,hb,hactive,hbad⟩ := hpaid a ha han haD hnot
        exact hbad (hc b hb ((active_congr (ih b hb (by omega))).mpr hactive))
      refine (hM a).mpr ⟨ha,han,hs,?_⟩
      intro b hb hactive
      exact hc b hb ((active_congr (ih b hb (by omega))).mpr hactive)
    · intro hMb
      obtain ⟨ha,han,_,hc⟩ := (hM a).mp hMb
      refine (hG a).mpr ⟨ha,han,?_⟩
      intro b hb hactive
      exact hc b hb ((active_congr (ih b hb (by omega))).mp hactive)

theorem masked_targets_forced {n D : ℕ} {T M : ℕ → Prop}
    (hM : MaskedGreedy n T M) (hV : ValidTargets n D T)
    {t : ℕ} (ht : T t) : M t := by
  obtain ⟨htp,htn,_,hanchor,hs⟩ := hV t ht
  refine (hM t).mpr ⟨htp,htn,hs,?_⟩
  intro b hb hactive
  rcases hactive with hB | ⟨_,hz⟩
  · exact (((hM b).mp hB).2.2.1 t ht (by omega)).symm
  · simpa [hz] using hanchor

/-- Exact reverse test: the hypothetical targets really occur iff every
removed row has an actual earlier blocker in the masked scan. -/
theorem targets_iff_debts {n D : ℕ} {B M T : ℕ → Prop}
    (hG : Greedy true n B) (hM : MaskedGreedy n T M)
    (hV : ValidTargets n D T) :
    (∀ t, T t → B t) ↔ DebtsCovered n D T M := by
  constructor
  · intro hT a ha han haD hnot
    have hBa : ¬ B a := fun h => hnot (actual_selected_safe hG hT h)
    have hc : ¬ ∀ b < a, Active true B b → Nat.Coprime (n-a) (n-b) :=
      fun h => hBa ((hG a).mpr ⟨ha,han,h⟩)
    push Not at hc
    obtain ⟨b,hb,hactive,hbad⟩ := hc
    exact ⟨b,hb,(active_congr (masked_agreement_of_targets (D := D) hG hM hT b (by omega))).mp hactive,hbad⟩
  · intro hp t ht
    exact (masked_agreement_of_debts hG hM hp t (hV t ht).2.2.1).mpr
      (masked_targets_forced hM hV ht)

theorem canonical_targets_iff_debts {n D : ℕ} {B T : ℕ → Prop}
    (hG : Greedy true n B) (hV : ValidTargets n D T) :
    (∀ t, T t → B t) ↔ DebtsCovered n D T (maskedBit n T) :=
  targets_iff_debts hG (maskedBit_spec n T) hV

/-- The first unpaid masked debt is the first actual divergence, not a
missing row that can be repaired by a later hypothetical owner. -/
theorem first_unpaid_debt {n a : ℕ} {B M T : ℕ → Prop}
    (hG : Greedy true n B) (hM : MaskedGreedy n T M)
    (ha : 0 < a) (han : a < n)
    (hprior : DebtsCovered n (a-1) T M)
    (hunsafe : ¬ TargetSafe n T a) (hunpaid : ¬ Paid n M a) :
    (∀ b < a, B b ↔ M b) ∧ B a ∧ ¬ M a := by
  have hp : ∀ b < a, B b ↔ M b := fun b hb =>
    masked_agreement_of_debts hG hM hprior b (by omega)
  refine ⟨hp,(hG a).mpr ⟨ha,han,?_⟩,?_⟩
  · intro b hb hactive
    by_contra hbad
    exact hunpaid ⟨b,hb,(active_congr (hp b hb)).mp hactive,hbad⟩
  · intro h
    exact hunsafe ((hM a).mp h).2.2.1

/-- Before ALL targets, an eligible row conflicting with even one target
must be paid by a positive selected owner, with a prime outside EVERY
target factor set. The same endpoint and deadlines are retained. -/
theorem external_debt {n b : ℕ} {B T : ℕ → Prop}
    (hG : Greedy true n B) (hT : ∀ t, T t → B t)
    (hb : 0 < b) (hbn : b < n) (hanchor : Nat.Coprime (n-b) n)
    (hfuture : ∀ t, T t → b < t) (hunsafe : ¬ TargetSafe n T b) :
    ∃ c q, 0 < c ∧ c < b ∧ B c ∧ q.Prime ∧ q ≤ b-c ∧
      q ∣ n-b ∧ q ∣ n-c ∧ ∀ t, T t → ¬ q ∣ n-t := by
  have hBb : ¬ B b := fun h => hunsafe (actual_selected_safe hG hT h)
  have hc : ¬ ∀ c < b, Active true B c → Nat.Coprime (n-b) (n-c) :=
    fun h => hBb ((hG b).mpr ⟨hb,hbn,h⟩)
  push Not at hc
  obtain ⟨c,hcb,hactive,hbad⟩ := hc
  have hBc : B c := by
    rcases hactive with h | ⟨_,hz⟩
    · exact h
    · exact False.elim (hbad (by simpa [hz] using hanchor))
  have hcpos := ((hG c).mp hBc).1
  obtain ⟨q,hq,hqb,hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hgap : q ∣ b-c := by
    rw [← show (n-c)-(n-b)=b-c by omega]
    exact Nat.dvd_sub hqc hqb
  refine ⟨c,q,hcpos,hcb,hBc,hq,Nat.le_of_dvd (by omega) hgap,hqb,hqc,?_⟩
  intro t ht hqt
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqt,hqc⟩)
    (((hG t).mp (hT t ht)).2.2 c (by have := hfuture t ht; omega) (Or.inl hBc))

/-- A virtual earlier witness rules out a later target regardless of
whether that witness itself is selected. Only its possible blocker
primes (q<=b), not all of its factors, need to be inherited. -/
theorem earlier_dominance_reject {n a b : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (hb : 0 < b) (hba : b < a) (han : a < n)
    (hshare : ¬ Nat.Coprime (n-a) (n-b))
    (hdom : ∀ q, q.Prime → q ≤ b → q ∣ n-b → q ∣ n-a) :
    ¬ B a := by
  intro hBa
  have hBb : ¬ B b := fun h => hshare (((hG a).mp hBa).2.2 b hba (Or.inl h))
  have hc : ¬ ∀ c < b, Active true B c → Nat.Coprime (n-b) (n-c) :=
    fun h => hBb ((hG b).mpr ⟨hb,by omega,h⟩)
  push Not at hc
  obtain ⟨c,hcb,hactive,hbad⟩ := hc
  obtain ⟨q,hq,hqb,hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hd : q ∣ b-c := by
    rw [← show (n-c)-(n-b)=b-c by omega]
    exact Nat.dvd_sub hqc hqb
  have hle := Nat.le_of_dvd (by omega : 0 < b-c) hd
  have hqa := hdom q hq (by omega) hqb
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqa,hqc⟩)
    (((hG a).mp hBa).2.2 c (by omega) hactive)

/-- Joint exclusion: a row can make a whole proposed future family
impossible even when no individual target has this certificate. -/
theorem joint_dominance_reject {n b : ℕ} {B T : ℕ → Prop}
    (hG : Greedy true n B) (hb : 0 < b) (hbn : b < n)
    (hanchor : Nat.Coprime (n-b) n) (hfuture : ∀ t, T t → b < t)
    (hunsafe : ¬ TargetSafe n T b)
    (hdom : ∀ q, q.Prime → q < b → q ∣ n-b → ∃ t, T t ∧ q ∣ n-t) :
    ¬ ∀ t, T t → B t := by
  intro hT
  obtain ⟨c,q,hcp,_,_,hq,hqgap,hqb,_,hout⟩ :=
    external_debt hG hT hb hbn hanchor hfuture hunsafe
  obtain ⟨t,ht,hqt⟩ := hdom q hq (by omega) hqb
  exact hout t ht hqt

/-- Donor to #111/#122: a quarter-rough candidate can be forced by
history-independent rejection of every dyadic predecessor, rather than
only by absence of anchor-eligible predecessors. -/
theorem quarter_forced_by_dominance {n a Y : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (he : n % 2 = 0) (ha : 8 ≤ a) (han : a < n)
    (hc : Quarter n a) (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y)
    (hY : 3*Y < a)
    (hdom : ∀ b p, OwnerTarget n b p → a = b+2*p → 2*b < a →
      (¬ Nat.Coprime (n-b) n) ∨
      ∃ c, 0 < c ∧ c < b ∧ ¬ Nat.Coprime (n-b) (n-c) ∧
        ∀ q, q.Prime → q ≤ c → q ∣ n-c → q ∣ n-b) :
    B a := by
  by_contra hno
  obtain ⟨b,p,hBb,ht,heq,hhalf⟩ :=
    (primorial_owner_transfer hG he ha han hc hcap hY).mp hno
  rcases hdom b p ht heq hhalf with hbad | ⟨c,hcp,hcb,hshare,hinc⟩
  · exact hbad (by
      simpa using (((hG b).mp hBb).2.2 0 ht.2.1 (Or.inr ⟨rfl,rfl⟩)))
  · exact earlier_dominance_reject hG hcp hcb (by have := ht.2.2.1; omega)
      hshare hinc hBb

/-- A single remaining external prime option is acquired before the
row's deadline whenever the proposed targets all really occur. -/
theorem singleton_external_deadline {n b p : ℕ} {B T : ℕ → Prop}
    (hG : Greedy true n B) (hT : ∀ t, T t → B t)
    (hb : 0 < b) (hbn : b < n) (hanchor : Nat.Coprime (n-b) n)
    (hfuture : ∀ t, T t → b < t) (hunsafe : ¬ TargetSafe n T b)
    (hunique : ∀ q, q.Prime → q < b → q ∣ n-b →
      (∀ t, T t → ¬ q ∣ n-t) → q = p) :
    ∃ c, 0 < c ∧ c < b ∧ B c ∧ p.Prime ∧ p ≤ b-c ∧ p ∣ n-c := by
  obtain ⟨c,q,hcp,hcb,hBc,hq,hgap,hqb,hqc,hout⟩ :=
    external_debt hG hT hb hbn hanchor hfuture hunsafe
  have heq := hunique q hq (by omega) hqb hout
  subst q
  exact ⟨c,hcp,hcb,hBc,hq,hgap,hqc⟩

set_option maxHeartbeats 800000 in
/-- The price of a compulsory external debt is additional to the
entire selected target mass. No transfer between endpoints or use of
the target mass twice is permitted. -/
theorem singleton_debt_joint_weight {n b p : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (T S : Finset ℕ)
    (hTS : T ⊆ S) (hS : ∀ a ∈ S, B a)
    (hb : 0 < b) (hbn : b < n) (hanchor : Nat.Coprime (n-b) n)
    (hfuture : ∀ t ∈ T, b < t)
    (hunsafe : ¬ TargetSafe n (fun t => t ∈ T) b)
    (hunique : ∀ q, q.Prime → q < b → q ∣ n-b →
      (∀ t ∈ T, ¬ q ∣ n-t) → q = p)
    (hcomplete : ∀ c, c < b → B c → c ∈ S) :
    (∑ t ∈ T, (1:ℚ)/t) + 1/((b-p : ℕ):ℚ) ≤ ∑ a ∈ S, (1:ℚ)/a := by
  classical
  obtain ⟨c,hcp,hcb,hBc,_,hgap,_⟩ :=
    singleton_external_deadline (T := fun t => t ∈ T) hG (fun t ht => hS t (hTS ht))
      hb hbn hanchor hfuture hunsafe hunique
  have hcs := hcomplete c hcb hBc
  have hct : c ∉ T := by
    intro ht
    have := hfuture c ht
    omega
  have hcost : (1:ℚ)/((b-p : ℕ):ℚ) ≤ 1/(c:ℚ) := by
    apply one_div_le_one_div_of_le
    · exact_mod_cast hcp
    · exact_mod_cast (show c ≤ b-p by omega)
  have hsubset : insert c T ⊆ S := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ht
    · exact hcs
    · exact hTS ht
  calc
    _ ≤ (∑ t ∈ T, (1:ℚ)/t) + 1/(c:ℚ) := add_le_add_right hcost _
    _ = ∑ a ∈ insert c T, (1:ℚ)/a := by
      rw [Finset.sum_insert hct,add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun a _ _ => by positivity)

/-- A predicate satisfying the exact anchored greedy specification exists.
The empty mask gives a nonvacuity bridge to the original scan. -/
theorem greedy_exists (n : ℕ) : ∃ B : ℕ → Prop, Greedy true n B := by
  refine ⟨maskedBit n (fun _ => False),?_⟩
  intro a
  simpa [TargetSafe] using maskedBit_spec n (fun _ => False) a

private theorem eq_prime_of_dvd {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hd : q ∣ p) : q = p := by
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · have := hq.two_le
    omega
  · exact h

private theorem factors_1557 {q : ℕ} (hq : q.Prime) (hd : q ∣ 1557) :
    q = 3 ∨ q = 173 := by
  have hd' : q ∣ 3*(3*173) := hd
  rcases hq.dvd_mul.mp hd' with h | h
  · exact Or.inl (eq_prime_of_dvd hq (by decide) h)
  · rcases hq.dvd_mul.mp h with h | h
    · exact Or.inl (eq_prime_of_dvd hq (by decide) h)
    · exact Or.inr (eq_prime_of_dvd hq (by norm_num) h)

private theorem factors_1529 {q : ℕ} (hq : q.Prime) (hd : q ∣ 1529) :
    q = 11 ∨ q = 139 := by
  have hd' : q ∣ 11*139 := hd
  rcases hq.dvd_mul.mp hd' with h | h
  · exact Or.inl (eq_prime_of_dvd hq (by decide) h)
  · exact Or.inr (eq_prime_of_dvd hq (by norm_num) h)

private theorem cap_1568 {q : ℕ} (hq : q.Prime) (hd : q ∣ 1568) :
    q ≤ 7 := by
  have hd' : q ∣ 2^5*7^2 := hd
  rcases hq.dvd_mul.mp hd' with h | h
  · have := eq_prime_of_dvd hq (by decide : Nat.Prime 2) (hq.dvd_of_dvd_pow h)
    omega
  · have := eq_prime_of_dvd hq (by decide : Nat.Prime 7) (hq.dvd_of_dvd_pow h)
    omega

/-- Beyond anchor and owner-1 eligibility: the rejected virtual witness
at 11 eliminates the arithmetically eligible predecessor 17. -/
theorem quarter_dominance_fixture {B : ℕ → Prop} (hG : Greedy true 1568 B) :
    B 39 ∧ ¬ B 17 ∧ ¬ B 11 ∧ Nat.Coprime (1568-17) 1568 ∧
      Nat.Coprime (1568-17) (1568-1) := by
  have hinc : ∀ q, q.Prime → q ≤ 11 → q ∣ 1568-11 → q ∣ 1568-17 := by
    intro q hq hle hd
    rcases factors_1557 hq hd with h | h
    · subst q; decide
    · omega
  have h17 := earlier_dominance_reject (a := 17) (b := 11) hG
    (by decide) (by decide) (by decide) (by decide) hinc
  have h11 : ¬ B 11 := by
    apply earlier_dominance_reject (b := 5) hG (by decide) (by decide)
      (by decide) (by decide)
    intro q hq hle hd
    have hd' : q ∣ 3*521 := hd
    rcases hq.dvd_mul.mp hd' with h | h
    · have heq := eq_prime_of_dvd hq (by decide : Nat.Prime 3) h
      subst q
      decide
    · have heq := eq_prime_of_dvd hq (by norm_num : Nat.Prime 521) h
      omega
  refine ⟨?_,h17,h11,by decide,by decide⟩
  refine quarter_forced_by_dominance (Y := 7) hG (by decide) (by decide) (by decide)
    ?_ (fun q hq hd => cap_1568 hq hd) (by decide) ?_
  · intro p hp hd
    rcases factors_1529 hp hd with h | h <;> omega
  · intro b p ht heq _
    obtain ⟨hp,hb,han,hpd,_⟩ := ht
    have hd : p ∣ 1529 := by
      have h := Nat.dvd_sub hpd (dvd_mul_left p 2)
      rwa [show (1568-b)-2*p = 1529 by omega] at h
    rcases factors_1529 hp hd with h | h
    · have hb17 : b = 17 := by omega
      subst b
      exact Or.inr ⟨11,by decide,by decide,by decide,hinc⟩
    · omega

/-- The joint certificate is genuinely stronger than this single-row
single-target dominance test: neither target alone inherits both labels. -/
theorem joint_dominance_fixture {B : ℕ → Prop} (hG : Greedy true 11 B) :
    ¬ (B 7 ∧ B 8) ∧ Nat.Coprime (11-7) (11-8) ∧
      Nat.Coprime (11-7) 11 ∧ Nat.Coprime (11-8) 11 ∧
      ¬ (∀ q, q.Prime → q ≤ 5 → q ∣ 11-5 → q ∣ 11-7) ∧
      ¬ (∀ q, q.Prime → q ≤ 5 → q ∣ 11-5 → q ∣ 11-8) := by
  refine ⟨?_,by decide,by decide,by decide,?_,?_⟩
  · rintro ⟨h7,h8⟩
    let T : ℕ → Prop := fun t => t = 7 ∨ t = 8
    refine (joint_dominance_reject (T := T) (b := 5) hG (by decide)
      (by decide) (by decide) ?_ ?_ ?_) ?_
    · intro t ht
      change t = 7 ∨ t = 8 at ht
      rcases ht with h | h <;> omega
    · intro hs
      have h := hs 7 (Or.inl rfl) (by decide)
      exact (by decide : ¬ Nat.Coprime (11-5) (11-7)) h
    · intro q hq hlt hd
      have htwo := hq.two_le
      have hd' : q ∣ 2*3 := hd
      rcases hq.dvd_mul.mp hd' with h | h
      · have heq := eq_prime_of_dvd hq (by decide : Nat.Prime 2) h
        subst q
        exact ⟨7,Or.inl rfl,by decide⟩
      · have heq := eq_prime_of_dvd hq (by decide : Nat.Prime 3) h
        subst q
        exact ⟨8,Or.inr rfl,by decide⟩
    · intro t ht
      change t = 7 ∨ t = 8 at ht
      rcases ht with h | h
      · simpa [h] using h7
      · simpa [h] using h8
  · intro h
    exact (by decide : ¬ 3 ∣ 11-7) (h 3 (by decide) (by decide) (by decide))
  · intro h
    exact (by decide : ¬ 2 ∣ 11-8) (h 2 (by decide) (by decide) (by decide))

#print axioms singleton_external_deadline
#print axioms singleton_debt_joint_weight
#print axioms greedy_exists
#print axioms quarter_dominance_fixture
#print axioms joint_dominance_fixture

#print axioms maskedBit_spec
#print axioms actual_selected_safe
#print axioms masked_agreement_of_targets
#print axioms masked_agreement_of_debts
#print axioms masked_targets_forced
#print axioms targets_iff_debts
#print axioms canonical_targets_iff_debts
#print axioms first_unpaid_debt
#print axioms external_debt
#print axioms earlier_dominance_reject
#print axioms joint_dominance_reject
#print axioms quarter_forced_by_dominance

end Erdos460.HalfRough
