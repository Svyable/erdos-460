import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity
import AcquisitionFixedPoint

open Finset
namespace Erdos460.Acquisition.ShiftTail

noncomputable def mass (A : Finset ℕ) : ℝ := ∑ a ∈ A, 1 / (a : ℝ)

private theorem row_bound {n Y q : ℕ} (hY : 0 < Y) (hq : Y ≤ q) :
    mass ((Icc 1 n).filter fun a => q ≤ a ∧ q ∣ n-a) ≤
      (1 + Real.log n) / Y := by
  let R := (Icc 1 n).filter fun a => q ≤ a ∧ q ∣ n-a
  have hq0 : 0 < q := by omega
  have row (a : ℕ) (ha : a ∈ R) :
      1 ≤ a/q ∧ a/q ≤ n ∧ a%q = n%q := by
    obtain ⟨hi,h,hd⟩ := mem_filter.mp ha
    have han := (mem_Icc.mp hi).2
    refine ⟨(Nat.le_div_iff_mul_le hq0).mpr (by simpa using h),
      (Nat.div_le_self _ _).trans han, ?_⟩
    calc
      a%q = (a+(n-a))%q := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
      _ = n%q := by rw [Nat.add_sub_of_le han]
  have inj : Set.InjOn (fun a => a/q) (R : Set ℕ) := by
    intro a ha b hb e
    change a/q=b/q at e
    have h := Nat.mod_add_div a q
    rw [(row a ha).2.2,e,← (row b hb).2.2,Nat.mod_add_div] at h
    exact h.symm
  have sub : R.image (fun a => a/q) ⊆ Icc 1 n := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨(row a ha).1,(row a ha).2.1⟩
  calc
    _ ≤ ∑ a ∈ R, (1 / ((a/q : ℕ) : ℝ)) / Y := by
      apply sum_le_sum
      intro a ha
      have h : 0 < a/q := (row a ha).1
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (Nat.mul_le_mul_left (a/q) hq).trans (Nat.div_mul_le_self a q)
    _ = mass (R.image fun a => a/q) / Y := by
      unfold mass
      rw [sum_image inj, sum_div]
    _ ≤ mass (Icc 1 n) / Y := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [mass, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        one_div] using harmonic_le_one_add_log n

private theorem union_bound (U V : Finset ℕ) : mass (U ∪ V) ≤ mass U + mass V := by
  have h : 0 ≤ mass (U ∩ V) := sum_nonneg fun _ _ => by positivity
  exact (le_add_of_nonneg_right h).trans
    (show mass (U ∪ V) + mass (U ∩ V) = mass U + mass V from sum_union_inter).le

private theorem cover_bound (T : Finset ℕ) (f : ℕ → Finset ℕ) (c : ℝ)
    (h : ∀ i ∈ T, mass (f i) ≤ c) : mass (T.biUnion f) ≤ T.card * c := by
  induction T using Finset.induction_on with
  | empty => simp [mass]
  | @insert i T hi ih =>
    rw [biUnion_insert, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul, add_comm (_ * c) c]
    exact (union_bound _ _).trans (add_le_add (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj)))

private theorem label_count {m n : ℕ} (hm : 0 < m) (hl : m ≤ n) :
    m.primeFactors.card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    _ = ∏ _p ∈ m.primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ m.primeFactors, p :=
      prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    _ ≤ n := hl

def hits (n Y b : ℕ) : Finset ℕ :=
  ((n-b).primeFactors.filter (fun q => Y ≤ q)).biUnion
    fun q => (Icc 1 n).filter fun a => q ≤ a ∧ q ∣ n-a

theorem simultaneous_loss {n Y : ℕ} (hY : 0 < Y) (F : Finset ℕ)
    (hf : ∀ b ∈ F, b < n) :
    mass (F.biUnion (hits n Y)) ≤
      F.card * ((Nat.log 2 n : ℝ) * ((1 + Real.log n) / Y)) := by
  apply cover_bound
  intro b hb
  have h := hf b hb
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hc : 0 ≤ (1 + Real.log n) / Y :=
    div_nonneg (add_nonneg zero_le_one (Real.log_nonneg hn)) (by positivity)
  unfold hits
  refine (cover_bound _ _ ((1 + Real.log n) / Y)
    (fun q hq => row_bound hY (mem_filter.mp hq).2)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hc
  exact_mod_cast (card_filter_le _ _).trans
    (label_count (by omega : 0 < n-b) (Nat.sub_le _ _))

def Label (n a q : ℕ) : Prop := q.Prime ∧ q ≤ a ∧ q ∣ n-a

/-- The rejection can be chronological, or any witness against roughness. -/
def Witness (n a b : ℕ) : Prop := b < a ∧ ∃ q, Label n a q ∧ q ∣ n-b

def Avoids (n a : ℕ) (F : Finset ℕ) : Prop :=
  ∀ q, Label n a q → ∀ b ∈ F, ¬ q ∣ n-b

/-- No restriction on how the forbidden marks or the witness map are chosen. -/
theorem fresh_matching {n Y : ℕ} (hn : 1 ≤ n) (hy : 0 < Y)
    (A : Finset ℕ) (w : ℕ → ℕ) (ha : ∀ a ∈ A, a < n ∧ Witness n a (w a))
    (hs : ∀ a ∈ A, ∀ q, Label n a q → Y ≤ q)
    (k : ℕ) (F : Finset ℕ) (hf : ∀ b ∈ F, b < n)
    (cost : ((F.card : ℝ) + 2*k) * ((Nat.log 2 n : ℝ) * ((1 + Real.log n) / Y)) <
      mass A) :
    ∃ T ⊆ A, T.card = k ∧ Set.InjOn w (T : Set ℕ) ∧
      (∀ a ∈ T, Avoids n a F) ∧
      ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ q, Label n a q → ¬ Label n c q := by
  induction k generalizing F with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp, by simp, by simp⟩
  | succ k ih =>
    have hp : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hbase : 0 ≤ (Nat.log 2 n : ℝ) * ((1 + Real.log n) / Y) := by positivity
    have ex : ∃ a ∈ A, Avoids n a F := by
      by_contra! he
      have sub : A ⊆ F.biUnion (hits n Y) := by
        intro a h
        have bad := he a h
        unfold Avoids at bad
        push Not at bad
        obtain ⟨q,hq,b,hb,hd⟩ := bad
        exact mem_biUnion.mpr ⟨b,hb,mem_biUnion.mpr ⟨q,
          mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq.1,hd,Nat.sub_ne_zero_of_lt (hf b hb)⟩,
            hs a h q hq⟩,mem_filter.mpr ⟨mem_Icc.mpr
            ⟨hq.1.one_lt.le.trans hq.2.1,(ha a h).1.le⟩,hq.2⟩⟩⟩
      have small : mass A ≤ mass (F.biUnion (hits n Y)) :=
        sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
      exact (not_lt_of_ge ((small.trans (simultaneous_loss hy F hf)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hbase))) cost
    obtain ⟨a,haA,havoid⟩ := ex
    obtain ⟨han,hwa,q,hq,hd⟩ := ha a haA
    let G := insert a (insert (w a) F)
    have hg : ∀ b ∈ G, b < n := by
      intro b hb
      simp only [G,mem_insert] at hb
      rcases hb with rfl|rfl|h
      · exact han
      · exact hwa.trans han
      · exact hf b h
    have cg : G.card + 2*k ≤ F.card + 2*(k+1) := by
      have h1 := card_insert_le a (insert (w a) F)
      have h2 := card_insert_le (w a) F
      unfold G
      omega
    have cg' : (G.card:ℝ) + 2*k ≤ (F.card:ℝ) + 2*((k+1:ℕ):ℝ) := by exact_mod_cast cg
    obtain ⟨T,ht,hcard,hi,hfree,hdist⟩ := ih G hg
      ((mul_le_mul_of_nonneg_right cg' hbase).trans_lt cost)
    have neq : ∀ c ∈ T, w c ≠ w a := by
      intro c hc e
      obtain ⟨_,_,p,hp',hd'⟩ := ha c (ht hc)
      rw [e] at hd'
      exact hfree c hc p hp' (w a) (by simp [G]) hd'
    have sep : ∀ c ∈ T, ∀ p, Label n a p → ¬ Label n c p :=
      fun c hc p l l' => hfree c hc p l' a (by simp [G]) l.2.2
    refine ⟨insert a T,insert_subset haA ht,?_,?_,?_,?_⟩
    · rw [card_insert_of_notMem (fun h => neq a h rfl),hcard]
    · intro i hi' j hj' e
      rcases mem_insert.mp hi' with rfl|hit
      · rcases mem_insert.mp hj' with rfl|hj'
        · rfl
        · exact False.elim (neq j hj' e.symm)
      · rcases mem_insert.mp hj' with rfl|hj'
        · exact False.elim (neq i hit e)
        · exact hi hit hj' e
    · intro c hc
      rcases mem_insert.mp hc with rfl|h
      · exact havoid
      · exact fun p l b hb => hfree c h p l b (by simp [G,hb])
    · intro i hi' j hj' ne p li lj
      rcases mem_insert.mp hi' with rfl|hit
      · rcases mem_insert.mp hj' with rfl|hj'
        · exact ne rfl
        · exact sep j hj' p li lj
      · rcases mem_insert.mp hj' with rfl|hj'
        · exact sep i hit p lj li
        · exact hdist i hit j hj' ne p li lj

theorem greedy_witness {n a : ℕ} {S : ℕ → Prop} (g : Greedy n S)
    (ha : a < n) (hr : ¬ S a) : ∃ b, S b ∧ Witness n a b := by
  by_contra! h
  apply hr
  apply (g a).mpr
  refine ⟨ha,?_⟩
  intro b hb hsb
  apply (coprime_iff_no_common_prime (by omega : 0 < n-a)).mpr
  intro p hp hd hd'
  have hu := Nat.dvd_sub hd' hd
  rw [show n-b-(n-a)=a-b by omega] at hu
  have hle := Nat.le_of_dvd (by omega : 0 < a-b) hu
  have hp' : Nat.Prime p := by rw [Nat.prime_def]; exact hp
  exact h b hsb ⟨hb,p,⟨hp',by omega,hd⟩,hd'⟩

theorem nonrough_witness {n a : ℕ} (ha : a < n)
    (hr : ¬ ∀ q, Nat.Prime q → q ∣ n-a → a < q) :
    ∃ b, Witness n a b := by
  push Not at hr
  obtain ⟨q,hq,hd,hl⟩ := hr
  have := hq.pos
  refine ⟨a-q,by omega,q,⟨hq,hl,hd⟩,?_⟩
  rw [show n-(a-q)=n-a+q by omega]
  exact Nat.dvd_add hd (Nat.dvd_refl _)

#print axioms simultaneous_loss
#print axioms fresh_matching
#print axioms greedy_witness
#print axioms nonrough_witness

end Erdos460.Acquisition.ShiftTail
