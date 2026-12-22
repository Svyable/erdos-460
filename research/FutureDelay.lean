import research.FutureTransfer

open Finset
namespace Erdos460.PowerWindow
open SixReturns

/-- Charge only to later selected marks at which the delay times
the number of available prime labels fits inside B. -/
def Fits (n s T p m q B : ℕ) : Prop :=
  Key n s T p q ∧ m < n-(s+p) ∧ q ∣ m ∧
    m.primeFactors.card * (n-m) ≤ B * (s+p)

noncomputable def slow (n s D T : ℕ) (A : Finset ℕ) (B : ℕ) :=
  open Classical in (live true n s D T A).filter fun p =>
    ∀ m ∈ A, ∀ q, ¬ Fits n s T p m q B

private theorem one_label {n s D T m q B : ℕ} {S : Finset ℕ}
    (hi : s+D < n) (dt : D ≤ T) (mn : m < n) (hq : q ∈ m.primeFactors)
    (h : ∀ p ∈ S, 0 < p ∧ p ≤ D ∧ Fits n s T p m q B) :
    mass s S ≤ 2 * ((B:ℝ) / (m.primeFactors.card * ((n-m:ℕ):ℝ))) := by
  classical
  let F := fun p : ℕ => decide (s+p < q)
  have inj : Set.InjOn F (S : Set ℕ) := by
    intro p hp r hr e
    obtain ⟨_,pd,kp,_⟩ := h p hp
    obtain ⟨_,rd,kr,_⟩ := h r hr
    have heq : s+p < q ↔ s+r < q := by simpa [F] using e
    by_cases u : s+p < q
    · have v := heq.mp u
      have a := (Nat.mem_primeFactors.mp kp.1).2.1
      have b := (Nat.mem_primeFactors.mp kr.1).2.1
      rcases lt_trichotomy p r with l | l | l
      · have := Nat.le_of_dvd (by omega : 0 < n-(s+p)-(n-(s+r))) (Nat.dvd_sub a b)
        omega
      · exact l
      · have := Nat.le_of_dvd (by omega : 0 < n-(s+r)-(n-(s+p))) (Nat.dvd_sub b a)
        omega
    · obtain ⟨i,li,di⟩ := kp.2.resolve_left u
      obtain ⟨j,lj,dj⟩ := kr.2.resolve_left (mt heq.mpr u)
      exact separated (q := q) hi pd rd ⟨i,dt.trans_lt li,di⟩ ⟨j,dt.trans_lt lj,dj⟩
  have card : S.card ≤ 2 := by
    have a : S.image F ⊆ (univ : Finset Bool) := subset_univ _
    simpa [card_image_of_injOn inj] using card_le_card a
  let c : ℝ := B / ((m.primeFactors.card:ℝ) * ((n-m:ℕ):ℝ))
  calc
    _ ≤ ∑ _p ∈ S, c := by
      apply sum_le_sum
      intro p hp
      obtain ⟨pl,_,_,_,_,a⟩ := h p hp
      have cp : 0 < (m.primeFactors.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨q,hq⟩
      have mp : 0 < ((n-m:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt mn
      unfold c
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast a
    _ ≤ 2*c := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by unfold c; positivity)

private theorem family {S M : Finset ℕ} (s : ℕ) {R : ℕ → ℕ → Prop}
    [∀ m, DecidablePred (R m)] (h : ∀ p ∈ S, ∃ m ∈ M, R m p) :
    mass s S ≤ ∑ m ∈ M, mass s (S.filter (R m)) := by
  unfold mass
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  obtain ⟨m,hm,u⟩ := h p hp
  have a := single_le_sum (f := fun i => if R i p then (1:ℝ)/((s+p:ℕ):ℝ) else 0)
    (fun i _ => by split <;> positivity) hm
  rwa [ite_eq_left u] at a

theorem delay_charge {n s D T : ℕ} {A : Finset ℕ} (G : Greedy true n A)
    (hi : s+D < n) (dt : D ≤ T) (B : ℕ) :
    mass s (live true n s D T A) ≤ mass s (slow n s D T A B) + 2*B*weight n A := by
  classical
  let V := live true n s D T A
  let W := slow n s D T A B
  let S := V \ W
  let R := fun m p : ℕ => ∃ q, Fits n s T p m q B
  have hit : ∀ p ∈ S, ∃ m ∈ A, R m p := by
    intro p hp
    obtain ⟨v,w⟩ := mem_sdiff.mp hp
    by_contra! no
    exact w (mem_filter.mpr ⟨v,fun m hm q h => no m hm ⟨q,h⟩⟩)
  have c : mass s S ≤ 2*B*weight n A := by
    apply (family s hit).trans
    rw [weight,mul_sum]
    apply sum_le_sum
    intro m hm
    have ran := mem_Ico.mp (G.1.1 hm)
    let U := S.filter (R m)
    let L := fun q p => Fits n s T p m q B
    have lh : ∀ p ∈ U, ∃ q ∈ m.primeFactors, L q p := by
      intro p hp
      obtain ⟨_,q,k⟩ := mem_filter.mp hp
      exact ⟨q,Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp k.1.1).1,
        k.2.2.1,by omega⟩,k⟩
    apply (family s lh).trans
    calc
      _ ≤ ∑ _q ∈ m.primeFactors, 2 * ((B:ℝ) / (m.primeFactors.card * ((n-m:ℕ):ℝ))) := by
        apply sum_le_sum
        intro q hq
        apply one_label hi dt ran.2 hq
        intro p hp
        obtain ⟨u,k⟩ := mem_filter.mp hp
        have v := (mem_sdiff.mp (mem_filter.mp u).1).1
        have r := (mem_filter.mp (mem_filter.mp (mem_filter.mp v).1).1).1
        have := mem_Icc.mp (mem_filter.mp r).1
        exact ⟨by omega,by omega,k⟩
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        by_cases a : m.primeFactors.card = 0
        · rw [a,Nat.cast_zero,zero_mul]; positivity
        have cp : 0 < (m.primeFactors.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero a
        have mp : 0 < ((n-m:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ran.2
        exact le_of_eq (by field_simp)
  have e : mass s S + mass s W = mass s V := by
    unfold mass
    exact sum_sdiff (show W ⊆ V from filter_subset _ _)
  change mass s V ≤ mass s W + _
  linarith

theorem delay_or_many (K B : ℕ) (hk : 0 < K) (C : ℝ) :
    ∃ a N : ℕ, 0 < a ∧ ∀ n ≥ N, ∀ A, Greedy true n A →
      ∃ s ≤ 1, 2 ∣ n-s ∧
      let D := (Nat.log 2 n)^a
      C < weight n A + mass s (slow n s D (D^K) A B) := by
  obtain ⟨a,N,ha,h⟩ := transfer K hk ((1+2*B)*C)
  refine ⟨a,N,ha,?_⟩
  intro n hn A G
  obtain ⟨s,hs,e,_,hi,t⟩ := h n hn A G
  refine ⟨s,hs,e,?_⟩
  let D := (Nat.log 2 n)^a
  have z := delay_charge G hi (Nat.le_self_pow hk.ne' D) B
  have u : 0 ≤ mass s (slow n s D (D^K) A B) := by unfold mass; positivity
  change C < weight n A + mass s (slow n s D (D^K) A B)
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 1+2*B)
  have v := t true
  unfold D at *
  nlinarith only [v,z,mul_nonneg (Nat.cast_nonneg (α := ℝ) B) u]

/-- A bounded rough endpoint must produce the whole surplus either as
proper selected weight or on probes with no affordable later key. -/
theorem rough_pressure (K B : ℕ) (hk : 0 < K) (R C : ℝ) :
    ∃ a N : ℕ, 0 < a ∧ ∀ n ≥ N, ProblemSpec.forcedWeight n ≤ R →
      ∀ A, Greedy true n A → ∃ s ≤ 1, 2 ∣ n-s ∧
        let D := (Nat.log 2 n)^a
        C < properWeight n A + mass s (slow n s D (D^K) A B) := by
  obtain ⟨a,N,ha,h⟩ := delay_or_many K B hk (R+C)
  refine ⟨a,N,ha,?_⟩
  intro n hn r A G
  obtain ⟨s,hs,e,u⟩ := h n hn A G
  rw [ProblemSpec.full_split G] at u
  exact ⟨s,hs,e,by linarith⟩

end Erdos460.PowerWindow
#print axioms Erdos460.PowerWindow.delay_charge
#print axioms Erdos460.PowerWindow.delay_or_many
#print axioms Erdos460.PowerWindow.rough_pressure
