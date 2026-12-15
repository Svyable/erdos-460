import WeightedHall
import AcquisitionFixedPoint
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option warningAsError true

namespace Erdos460.ComplementSieve
open Erdos460.Acquisition Erdos460.WeightedHall
open Finset

theorem prime_bridge (q : ℕ) : Acquisition.Prime q ↔ q.Prime := by
  unfold Acquisition.Prime
  rw [Nat.prime_def]
  constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by omega,h2⟩

/-- A row-dependent prime mask, a time interval, and an owner predicate.
The product contains each eligible prime label exactly once, not each row
or each owner. Time zero is excluded deliberately. -/
noncomputable def labels (n : ℕ) (tau : ℕ → ℕ) (lo hi : ℕ)
    (allow pool : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.range (n+1)).filter fun q =>
    Acquisition.Prime q ∧ allow q ∧ 0 < tau q ∧ lo ≤ tau q ∧ tau q < hi ∧ pool (tau q)

theorem mem_labels {n lo hi q : ℕ} {tau : ℕ → ℕ}
    {allow pool : ℕ → Prop} :
    q ∈ labels n tau lo hi allow pool ↔
      q ≤ n ∧ Acquisition.Prime q ∧ allow q ∧ 0 < tau q ∧
      lo ≤ tau q ∧ tau q < hi ∧ pool (tau q) := by
  classical
  simp [labels, Nat.lt_succ_iff]

noncomputable def labelProduct (n : ℕ) (tau : ℕ → ℕ) (lo hi : ℕ)
    (allow pool : ℕ → Prop) : ℕ :=
  ∏ q ∈ labels n tau lo hi allow pool, q

private theorem coprime_product_iff (m : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, Acquisition.Prime q) :
    Nat.Coprime m (∏ q ∈ Q, q) ↔ ∀ q ∈ Q, ¬ q ∣ m := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert q Q hq ih =>
    rw [Finset.prod_insert hq, Nat.coprime_mul_iff_right]
    rw [ih (fun r hr => hQ r (Finset.mem_insert_of_mem hr))]
    have hp := (prime_bridge q).mp (hQ q (Finset.mem_insert_self q Q))
    rw [@Nat.coprime_comm m q, hp.coprime_iff_not_dvd]
    simp only [Finset.mem_insert, forall_eq_or_imp]

/-- An exact product sieve for any one row, including row-dependent
prime masks and arbitrary time intervals. -/
theorem sift_iff {n a lo hi : ℕ} {tau : ℕ → ℕ}
    {allow pool : ℕ → Prop} (ha : a < n) :
    Nat.Coprime (n-a) (labelProduct n tau lo hi allow pool) ↔
      ¬ ∃ q, Acquisition.Prime q ∧ allow q ∧ q ∣ n-a ∧
        0 < tau q ∧ lo ≤ tau q ∧ tau q < hi ∧ pool (tau q) := by
  unfold labelProduct
  rw [coprime_product_iff _ _ (fun q hq => (mem_labels.mp hq).2.1)]
  constructor
  · intro h
    rintro ⟨q,hq,hallow,hdiv,hpos,hlo,hhi,hpool⟩
    have hqn := Nat.le_of_dvd (by omega : 0 < n-a) hdiv
    exact h q (mem_labels.mpr ⟨by omega,hq,hallow,hpos,hlo,hhi,hpool⟩) hdiv
  · intro h q hq hdiv
    obtain ⟨_,hp,hal,hpos,hlo,hhi,hpool⟩ := mem_labels.mp hq
    exact h ⟨q,hp,hal,hdiv,hpos,hlo,hhi,hpool⟩

/-- Time splitting is literal multiplication of disjoint prime pools. -/
theorem labelProduct_split {n lo mid hi : ℕ} {tau : ℕ → ℕ}
    {allow pool : ℕ → Prop} (hl : lo ≤ mid) (hh : mid ≤ hi) :
    labelProduct n tau lo hi allow pool =
      labelProduct n tau lo mid allow pool * labelProduct n tau mid hi allow pool := by
  classical
  have hd : Disjoint (labels n tau lo mid allow pool) (labels n tau mid hi allow pool) := by
    apply Finset.disjoint_left.mpr
    intro q hq hr
    have h1 := (mem_labels.mp hq).2.2.2.2.2.1
    have h2 := (mem_labels.mp hr).2.2.2.2.1
    omega
  have he : labels n tau lo hi allow pool =
      labels n tau lo mid allow pool ∪ labels n tau mid hi allow pool := by
    ext q
    simp only [Finset.mem_union, mem_labels]
    constructor
    · rintro ⟨hqn,hp,hal,hpos,hlo,hhi,hpool⟩
      by_cases h : tau q < mid
      · exact Or.inl ⟨hqn,hp,hal,hpos,hlo,h,hpool⟩
      · exact Or.inr ⟨hqn,hp,hal,hpos,by omega,hhi,hpool⟩
    · rintro (⟨hqn,hp,hal,hpos,hlo,hhi,hpool⟩ | ⟨hqn,hp,hal,hpos,hlo,hhi,hpool⟩)
      · exact ⟨hqn,hp,hal,hpos,hlo,by omega,hpool⟩
      · exact ⟨hqn,hp,hal,hpos,by omega,hhi,hpool⟩
  unfold labelProduct
  rw [he, Finset.prod_union hd]

/-- Actual earlier positive owners reached by allowed prime labels.
The mask need not be the same for different labeled rows. -/
noncomputable def maskedNeighborhood (n : ℕ) (tau : ℕ → ℕ) (a : ℕ)
    (allow : ℕ → Prop) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun b =>
    0 < b.val ∧ b.val < a ∧ ∃ q, Acquisition.Prime q ∧ allow q ∧ q ∣ n-a ∧ tau q = b.val

theorem mem_maskedNeighborhood {n a : ℕ} {tau : ℕ → ℕ}
    {allow : ℕ → Prop} {b : Fin n} :
    b ∈ maskedNeighborhood n tau a allow ↔
      0 < b.val ∧ b.val < a ∧ ∃ q, Acquisition.Prime q ∧ allow q ∧ q ∣ n-a ∧ tau q = b.val := by
  classical
  simp [maskedNeighborhood]

/-- The mask cannot make a fictional owner: the ledger certifies every
retained edge and its positive prime gap. -/
theorem masked_edge_actual {n a : ℕ} {tau : ℕ → ℕ} {allow : ℕ → Prop}
    (h : Ledger n tau) (ha : a < n) {b : Fin n}
    (hb : b ∈ maskedNeighborhood n tau a allow) :
    Fresh n tau b.val ∧ ∃ q, Acquisition.Prime q ∧ allow q ∧ q ∣ n-a ∧
      q ∣ (a-b.val) ∧ tau q = b.val := by
  obtain ⟨hbpos,hba,q,hq,hal,hdiv,ht⟩ := mem_maskedNeighborhood.mp hb
  obtain ⟨hf,hqb⟩ := ((ledger_to_schedule h).owns q hq b.val b.isLt).mp ht
  have hg := Nat.dvd_sub hqb hdiv
  rw [show n-b.val-(n-a) = a-b.val by omega] at hg
  exact ⟨hf,q,hq,hal,hdiv,hg,ht⟩

def outside {n : ℕ} (B : Finset (Fin n)) (b : ℕ) : Prop :=
  ∀ c : Fin n, c.val = b → c ∉ B

/-- Complement-sieve bridge: a whole neighborhood is trapped in B iff
the row avoids the prime product of earlier owners outside B. This also
handles empty neighborhoods, exactly as the Hall trapped-row definition. -/
theorem trapped_iff_sift {n a : ℕ} {tau : ℕ → ℕ}
    {allow : ℕ → Prop} (ha : a < n) (B : Finset (Fin n)) :
    maskedNeighborhood n tau a allow ⊆ B ↔
      Nat.Coprime (n-a) (labelProduct n tau 0 a allow (outside B)) := by
  rw [sift_iff ha]
  constructor
  · intro h
    rintro ⟨q,hq,hal,hdiv,hpos,_,ht,hout⟩
    let b : Fin n := ⟨tau q,by omega⟩
    have hb : b ∈ maskedNeighborhood n tau a allow :=
      mem_maskedNeighborhood.mpr ⟨hpos,ht,q,hq,hal,hdiv,rfl⟩
    exact hout b rfl (h hb)
  · intro h b hb
    by_contra hn
    obtain ⟨hpos,hba,q,hq,hal,hdiv,ht⟩ := mem_maskedNeighborhood.mp hb
    apply h
    refine ⟨q,hq,hal,hdiv,by omega,Nat.zero_le _,by omega,?_⟩
    intro c hc hcb
    have he : c = b := Fin.ext (by omega)
    exact hn (he ▸ hcb)

/-- If the prefix ends at L<=a, an eligible label dividing the row
cannot have been acquired in [L,a) when q exceeds the window width. -/
theorem no_local_label {n a L q : ℕ} {tau : ℕ → ℕ}
    (h : Ledger n tau) (ha : a < n) (hp : Acquisition.Prime q) (hdiv : q ∣ n-a)
    (hL : L ≤ tau q) (ht : tau q < a) : q ≤ a-L := by
  have ho := h.incidence q hp (by omega : tau q < n)
  have hg := Nat.dvd_sub ho hdiv
  rw [show n-tau q-(n-a) = a-tau q by omega] at hg
  have hq := Nat.le_of_dvd (by omega : 0 < a-tau q) hg
  omega

/-- Exact frozen prefix whenever the row's allowed labels are larger than
its distance from L. No assumption on the other prime divisors of its mark. -/
theorem sift_freeze {n a L : ℕ} {tau : ℕ → ℕ} {allow pool : ℕ → Prop}
    (h : Ledger n tau) (ha : a < n) (hL : L ≤ a)
    (hwide : ∀ q, Acquisition.Prime q → allow q → q ∣ n-a → a-L < q) :
    Nat.Coprime (n-a) (labelProduct n tau 0 a allow pool) ↔
      Nat.Coprime (n-a) (labelProduct n tau 0 L allow pool) := by
  rw [labelProduct_split (Nat.zero_le L) hL, Nat.coprime_mul_iff_right]
  have hlocal : Nat.Coprime (n-a) (labelProduct n tau L a allow pool) := by
    rw [sift_iff ha]
    rintro ⟨q,hq,hal,hdiv,_,hl,ht,_⟩
    exact (not_le_of_gt (hwide q hq hal hdiv)) (no_local_label h ha hq hdiv hl ht)
  exact ⟨fun h => h.1, fun h => ⟨h,hlocal⟩⟩

/-- Without the width hypothesis, the exact lost frozen survivor has
an eligible newly acquired label, not an arbitrary collision. -/
theorem frozen_loss_iff {n a L : ℕ} {tau : ℕ → ℕ} {allow pool : ℕ → Prop}
    (ha : a < n) (hL : L ≤ a) :
    (Nat.Coprime (n-a) (labelProduct n tau 0 L allow pool) ∧
      ¬ Nat.Coprime (n-a) (labelProduct n tau 0 a allow pool)) ↔
    (Nat.Coprime (n-a) (labelProduct n tau 0 L allow pool) ∧
      ∃ q, Acquisition.Prime q ∧ allow q ∧ q ∣ n-a ∧ 0 < tau q ∧
        L ≤ tau q ∧ tau q < a ∧ pool (tau q)) := by
  classical
  rw [labelProduct_split (Nat.zero_le L) hL, Nat.coprime_mul_iff_right, sift_iff ha (lo := L)]
  constructor
  · rintro ⟨hf,hbad⟩
    refine ⟨hf,?_⟩
    by_contra hno
    exact hbad ⟨hf,hno⟩
  · rintro ⟨hf,hex⟩
    exact ⟨hf,fun hc => hc.2 hex⟩

/-- Unfiltered masks recover precisely the full actual owner neighborhood. -/
theorem all_mask_eq_gcd {n a : ℕ} {tau : ℕ → ℕ}
    (h : Ledger n tau) (ha : a < n) (b : Fin n) :
    b ∈ maskedNeighborhood n tau a (fun _ => True) ↔
      0 < b.val ∧ b.val < a ∧ Fresh n tau b.val ∧
        ¬ Nat.Coprime (n-a) (n-b.val) := by
  rw [mem_maskedNeighborhood]
  constructor
  · rintro ⟨hpos,hba,q,hq,_,hdiv,ht⟩
    obtain ⟨hf,hqb⟩ := ((ledger_to_schedule h).owns q hq b.val b.isLt).mp ht
    exact ⟨hpos,hba,hf,Nat.not_coprime_of_dvd_of_dvd hq.1 hdiv hqb⟩
  · rintro ⟨hpos,hba,hf,hnc⟩
    have h' := (coprime_iff_no_common_prime (by omega : 0 < n-a)).not.mp hnc
    push Not at h'
    obtain ⟨q,hq,hdiv,hqb⟩ := h'
    exact ⟨hpos,hba,q,hq,trivial,hdiv,
      ((ledger_to_schedule h).owns q hq b.val b.isLt).mpr ⟨hf,hqb⟩⟩

/-- The original high-band mask excludes p and imposes both label
thresholds. The cofactor divisibility is then exactly mark divisibility. -/
def highMask (Z R p q : ℕ) : Prop := q ≠ p ∧ Z < q ∧ R*q < p

theorem high_mask_factor_iff {n a p m q Z R : ℕ}
    (hp : Acquisition.Prime p) (hq : Acquisition.Prime q) (hm : n-a = p*m) :
    (highMask Z R p q ∧ q ∣ n-a) ↔
      q ≠ p ∧ q ∣ m ∧ Z < q ∧ R*q < p := by
  unfold highMask
  rw [hm]
  constructor
  · rintro ⟨⟨hne,hZ,hR⟩,hd⟩
    have hqnp : ¬ q ∣ p := by
      intro hd'
      rcases hp.2 q hd' with he | he
      · have := hq.1
        omega
      · exact hne he
    exact ⟨hne,((prime_bridge q).mp hq).dvd_mul.mp hd |>.resolve_left hqnp,hZ,hR⟩
  · rintro ⟨hne,hd,hZ,hR⟩
    exact ⟨⟨hne,hZ,hR⟩,dvd_mul_of_dvd_right hd p⟩

/-- This is the high-band Legal predicate without importing an unmerged
branch: the caller must certify the row's exact factorization. -/
theorem high_neighborhood_iff {n a p m Z R : ℕ} {tau : ℕ → ℕ}
    (hp : Acquisition.Prime p) (hm : n-a = p*m) (b : Fin n) :
    b ∈ maskedNeighborhood n tau a (highMask Z R p) ↔
      ∃ q, Acquisition.Prime q ∧ q ≠ p ∧ q ∣ m ∧ Z < q ∧
        0 < tau q ∧ tau q < a ∧ R*q < p ∧ tau q = b.val := by
  rw [mem_maskedNeighborhood]
  constructor
  · rintro ⟨hpos,hba,q,hq,hal,hd,ht⟩
    obtain ⟨hne,hmq,hZ,hR⟩ := (high_mask_factor_iff hp hq hm).mp ⟨hal,hd⟩
    exact ⟨q,hq,hne,hmq,hZ,by omega,by omega,hR,ht⟩
  · rintro ⟨q,hq,hne,hmq,hZ,hpos,hba,hR,ht⟩
    obtain ⟨hal,hd⟩ := (high_mask_factor_iff hp hq hm).mpr ⟨hne,hmq,hZ,hR⟩
    exact ⟨by omega,by omega,q,hq,hal,hd,ht⟩

/-- The high-band product contains no target prime. Thus its exact
sieve acts on the cofactor itself, not on the full translated integer. -/
theorem high_sift_cofactor {n a p m Z R lo hi : ℕ} {tau : ℕ → ℕ}
    {pool : ℕ → Prop} (hp : Acquisition.Prime p) (hm : n-a = p*m) :
    Nat.Coprime (n-a) (labelProduct n tau lo hi (highMask Z R p) pool) ↔
      Nat.Coprime m (labelProduct n tau lo hi (highMask Z R p) pool) := by
  have hcop : Nat.Coprime p (labelProduct n tau lo hi (highMask Z R p) pool) := by
    unfold labelProduct
    rw [coprime_product_iff _ _ (fun q hq => (mem_labels.mp hq).2.1)]
    intro q hq hd
    obtain ⟨_,hprime,hmq,_,_,_,_⟩ := mem_labels.mp hq
    rcases hp.2 q hd with he | he
    · have := hprime.1
      omega
    · exact hmq.1 he
  rw [hm, Nat.coprime_mul_iff_left]
  exact ⟨fun h => h.2, fun h => ⟨hcop,h⟩⟩

/-- Sieve mass with exact row weights and row-specific masks. -/
noncomputable def siftMass {I : Type*} {M : Type*} [AddCommMonoid M]
    (rows : Finset I) (n : ℕ) (tau : ℕ → ℕ) (offset freeze : I → ℕ)
    (allow : I → ℕ → Prop) (pool : ℕ → Prop) (w : I → M) : M := by
  classical
  exact ∑ i ∈ rows, if Nat.Coprime (n-offset i)
    (labelProduct n tau 0 (freeze i) (allow i) pool) then w i else 0

theorem trapped_mass_eq_sift {I : Type*} {M : Type*} [AddCommMonoid M]
    (rows : Finset I) (n : ℕ) (tau : ℕ → ℕ) (offset : I → ℕ)
    (allow : I → ℕ → Prop) (B : Finset (Fin n)) (w : I → M)
    (hrow : ∀ i ∈ rows, offset i < n) :
    (∑ i ∈ rows.filter (fun i => maskedNeighborhood n tau (offset i) (allow i) ⊆ B), w i) =
      siftMass rows n tau offset offset allow (outside B) w := by
  classical
  rw [Finset.sum_filter]
  unfold siftMass
  apply Finset.sum_congr rfl
  intro i hi
  exact if_congr (trapped_iff_sift (hrow i hi) B) rfl rfl

/-- All trapped rows WITH a legal neighbor equal the difference of the
complement sieve and the all-owner sieve. Additive form avoids truncation
and applies also to rational or real weights. -/
theorem rejected_trapped_mass_add_sift {I : Type*} {M : Type*} [AddCommMonoid M]
    (rows : Finset I) (n : ℕ) (tau : ℕ → ℕ) (offset : I → ℕ)
    (allow : I → ℕ → Prop) (B : Finset (Fin n)) (w : I → M)
    (hrow : ∀ i ∈ rows, offset i < n) :
    (∑ i ∈ rows.filter (fun i => (maskedNeighborhood n tau (offset i) (allow i)).Nonempty ∧
      maskedNeighborhood n tau (offset i) (allow i) ⊆ B), w i) +
      siftMass rows n tau offset offset allow (outside (∅ : Finset (Fin n))) w =
      siftMass rows n tau offset offset allow (outside B) w := by
  classical
  rw [← trapped_mass_eq_sift rows n tau offset allow B w hrow,
      ← trapped_mass_eq_sift rows n tau offset allow ∅ w hrow]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let N := maskedNeighborhood n tau (offset i) (allow i)
  change (if N.Nonempty ∧ N ⊆ B then w i else 0) +
    (if N ⊆ ∅ then w i else 0) = (if N ⊆ B then w i else 0)
  by_cases he : N = ∅
  · simp [he]
  · have hne : N.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    have hsub : ¬ N ⊆ (∅ : Finset (Fin n)) := by simpa using he
    simp [hne,hsub]

/-- Every actual cut can be evaluated with frozen prefix products, for
arbitrary row-specific cuts. This does not assume independent rows. -/
theorem trapped_mass_eq_frozen_sift {I : Type*} {M : Type*} [AddCommMonoid M]
    (rows : Finset I) {n : ℕ} {tau : ℕ → ℕ} (h : Ledger n tau)
    (offset freeze : I → ℕ) (allow : I → ℕ → Prop) (B : Finset (Fin n)) (w : I → M)
    (hrow : ∀ i ∈ rows, offset i < n)
    (hfreeze : ∀ i ∈ rows, freeze i ≤ offset i)
    (hwide : ∀ i ∈ rows, ∀ q, Acquisition.Prime q → allow i q →
      q ∣ n-offset i → offset i-freeze i < q) :
    (∑ i ∈ rows.filter (fun i => maskedNeighborhood n tau (offset i) (allow i) ⊆ B), w i) =
      siftMass rows n tau offset freeze allow (outside B) w := by
  rw [trapped_mass_eq_sift rows n tau offset allow B w hrow]
  unfold siftMass
  apply Finset.sum_congr rfl
  intro i hi
  exact if_congr (sift_freeze h (hrow i hi) (hfreeze i hi) (hwide i hi)) rfl rfl

/-- Full Hall allocation equivalence using only frozen arithmetic products
for the cut evaluation. One global capacity per actual owner is retained. -/
theorem fullAllocation_iff_frozen_cuts {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} {tau : ℕ → ℕ} (h : Ledger n tau)
    (offset freeze : I → ℕ) (allow : I → ℕ → Prop)
    (d : I → ℕ) (c : Fin n → ℕ) (E : ℕ)
    (hrow : ∀ i, offset i < n)
    (hfreeze : ∀ i, freeze i ≤ offset i)
    (hwide : ∀ i q, Acquisition.Prime q → allow i q → q ∣ n-offset i → offset i-freeze i < q)
    (hN : ∀ i, 0 < d i → (maskedNeighborhood n tau (offset i) (allow i)).Nonempty) :
    FullAllocation (fun i => maskedNeighborhood n tau (offset i) (allow i)) d c E ↔
      ∀ B : Finset (Fin n),
        siftMass Finset.univ n tau offset freeze allow (outside B) d ≤
          (∑ b ∈ B, c b) + E := by
  rw [fullAllocation_iff_trappedMaximumDeficit_le _ _ _ _ hN,
      ← trappedCondition_iff_trappedMaximumDeficit_le]
  unfold TrappedCondition trappedRows
  have he (B : Finset (Fin n)) :=
    trapped_mass_eq_frozen_sift (Finset.univ : Finset I) h offset freeze allow B d
      (fun i _ => hrow i) (fun i _ => hfreeze i) (fun i _ => hwide i)
  simp only [he]

#print axioms prime_bridge
#print axioms sift_iff
#print axioms labelProduct_split
#print axioms masked_edge_actual
#print axioms trapped_iff_sift
#print axioms no_local_label
#print axioms sift_freeze
#print axioms frozen_loss_iff
#print axioms all_mask_eq_gcd
#print axioms high_mask_factor_iff
#print axioms high_neighborhood_iff
#print axioms high_sift_cofactor
#print axioms trapped_mass_eq_sift
#print axioms rejected_trapped_mass_add_sift
#print axioms trapped_mass_eq_frozen_sift
#print axioms fullAllocation_iff_frozen_cuts
end Erdos460.ComplementSieve

