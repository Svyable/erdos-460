import research.SiftedLocal

open Finset
namespace Erdos460.IntermediateLoss

/-- A linked child has age at least the square root of the height. -/
theorem link_age {n H m : ℕ} {U : Finset ℕ} (valid : U ⊆ Ico 1 n)
    (e : LocalLink n H U m) : H ≤ (n-m)*(n-m) := by
  obtain ⟨t,w,l,p,J,pr,d,g,_,cost⟩ := e
  have tn : t ≤ n := by
    rcases mem_insert.mp w with eq|u
    · omega
    · exact (mem_Ico.mp (valid u)).2.le
  have pl := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub g d)
  have low : H ≤ Nat.log 2 p * p := by
    apply le_trans _ cost
    have pos : 0 < 2 * max 1 (n-t) := by positivity
    exact (Nat.le_mul_of_pos_left H pos).trans (Nat.le_mul_of_pos_right _ (by omega))
  have pd : p ≤ n-m := by omega
  exact low.trans (Nat.mul_le_mul ((Nat.log_le_self _ _).trans pd) pd)

/-- A late parent at an odd mark cannot own a sufficiently old child
passing the half-age sieve, even with fixed additive slack A. -/
theorem linear_parent {n A m t p : ℕ} (old : 4+A < n-m)
    (pre : ∀ q : ℕ, q.Prime → q ∣ m → n-m ≤ 2*q + A)
    (lt : m < t) (pp : p.Prime) (d : p ∣ m) (g : p ∣ t) :
    n-t ≤ A ∨ 2 ∣ t := by
  have odd : ¬ 2 ∣ m := by
    intro e
    have := pre 2 Nat.prime_two e
    omega
  have op : ¬ 2 ∣ p := fun e => odd (dvd_trans e d)
  have bound := pre p pp d
  by_cases near : n-t ≤ A
  · exact Or.inl near
  right
  obtain ⟨j,eq⟩ := Nat.dvd_sub g d
  have one : j = 1 := by
    by_contra h
    have ne : j ≠ 0 := by
      intro e
      rw [e,mul_zero] at eq
      omega
    have twice := Nat.mul_le_mul_left p (show 2 ≤ j by omega)
    omega
  rw [one,mul_one] at eq
  omega

/-- Only a bounded number of even roots are needed. There is no bound on
the number, weight, or coprimality of the odd roots. -/
theorem linear_vanishing (A B : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H : ℕ, n ≤ 2^H →
      ∀ U R : Finset ℕ, U ⊆ Ico 1 n → (R.filter fun t => 2 ∣ t).card ≤ B →
      (∀ m ∈ U \ R, LocalLink n H U m) →
      (∀ m ∈ U \ R, LocalLink n H R m →
        ∀ q : ℕ, q.Prime → q ∣ m → n-m ≤ 2*q + A) →
      weight n (U \ R) < ε := by
  classical
  obtain ⟨Y,bound⟩ := sifted_forest (A+1+B) ε he
  let Z := 4 + 2*Y + A
  refine ⟨2^(Z*Z)+1,?_⟩
  intro n hn H height U R valid even edges pre
  have large : Z*Z < H :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_lt_of_le (show 2^(Z*Z) < n by omega) height)
  let S := U \ R
  have old : ∀ m ∈ S, Z < n-m := by
    intro m a
    by_contra! h
    exact (not_le_of_gt large) ((link_age valid (edges m a)).trans (Nat.mul_le_mul h h))
  let L := (U ∩ R).filter fun t => n-t ≤ A
  let E := (U ∩ R).filter fun t => 2 ∣ t
  let T := L ∪ E
  have count : T.card ≤ A+1+B := by
    have left : L.card ≤ A+1 := by
      rw [← card_range (A+1)]
      apply card_le_card_of_injOn (fun t => n-t)
      · intro t a
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp a).2)
      · intro i u j v e
        change n-i = n-j at e
        have := (mem_Ico.mp (valid (mem_inter.mp (mem_filter.mp u).1).1)).2
        have := (mem_Ico.mp (valid (mem_inter.mp (mem_filter.mp v).1).1)).2
        omega
    have right : E.card ≤ B := by
      apply le_trans _ even
      apply card_le_card
      intro t a
      obtain ⟨u,d⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨(mem_inter.mp u).2,d⟩
    exact (card_union_le _ _).trans (Nat.add_le_add left right)
  have sub : T ⊆ U ∩ R := union_subset (filter_subset _ _) (filter_subset _ _)
  have eq : (S ∪ T) \ T = S := by
    ext m
    simp only [mem_sdiff,mem_union]
    have h : m ∈ T → m ∈ R := fun a => (mem_inter.mp (sub a)).2
    unfold S
    simp only [mem_sdiff]
    tauto
  have good : S ∪ T ⊆ Ico 1 n :=
    union_subset (sdiff_subset.trans valid) (sub.trans (inter_subset_left.trans valid))
  have res := bound n H (lt_of_lt_of_le (Nat.succ_pos _) hn) (by omega) height
    (S ∪ T) T good count
  rw [eq] at res
  apply res
  · intro m a
    obtain ⟨t,b,l,p,J,pr,d,g,j,c⟩ := edges m a
    refine ⟨t,?_,l,p,J,pr,d,g,j,c⟩
    rcases mem_insert.mp b with e|u
    · exact mem_insert.mpr (Or.inl e)
    apply mem_insert_of_mem
    by_cases r : t ∈ R
    · have e : LocalLink n H R m := ⟨t,mem_insert_of_mem r,l,p,J,pr,d,g,j,c⟩
      have z := old m a
      unfold Z at z
      have v := linear_parent (A := A) (by omega : 4+A < n-m) (pre m a e) l pr d g
      exact mem_union.mpr (Or.inr (mem_union.mpr (v.imp
        (fun h => mem_filter.mpr ⟨mem_inter.mpr ⟨u,r⟩,h⟩)
        (fun h => mem_filter.mpr ⟨mem_inter.mpr ⟨u,r⟩,h⟩))))
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨u,r⟩))
  · intro m a e
    obtain ⟨t,b,l,p,J,pr,d,g,j,c⟩ := e
    have lift : LocalLink n H R m :=
      ⟨t,insert_subset_insert n (sub.trans inter_subset_right) b,l,p,J,pr,d,g,j,c⟩
    right
    intro q pq dq
    have := pre m a lift q pq dq
    have z := old m a
    unfold Z at z
    omega

theorem admissible_linear_vanishing (A : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H : ℕ, n ≤ 2^H →
      ∀ U R : Finset ℕ, U ⊆ Ico 1 n → Admissible n R →
      (∀ m ∈ U \ R, LocalLink n H U m) →
      (∀ m ∈ U \ R, LocalLink n H R m →
        ∀ q : ℕ, q.Prime → q ∣ m → n-m ≤ 2*q + A) →
      weight n (U \ R) < ε := by
  obtain ⟨N,bound⟩ := linear_vanishing A 1 ε he
  refine ⟨N,?_⟩
  intro n hn H height U R valid adm
  apply bound n hn H height U R valid
  apply card_le_one.mpr
  intro i u j v
  obtain ⟨a,d⟩ := mem_filter.mp u
  obtain ⟨b,g⟩ := mem_filter.mp v
  by_contra ne
  have dvd := Nat.dvd_gcd d g
  rw [show Nat.gcd i j = 1 from adm.2 a b ne] at dvd
  exact Nat.prime_two.not_dvd_one dvd

/-- The prime budget is essential. On a progression, arbitrarily heavy
actual rejections pass even the age-minus-two sieve, yet none can have
a LocalLink at any allowed height, even with arbitrary parents. -/
theorem unlinked_rejections (L : ℕ) (C B : ℝ) :
    ∃ M N : ℕ, 0 < M ∧ ∀ Q ≥ N, M ∣ Q →
      ∃ S : Finset ℕ,
        (∀ m ∈ S, m ∈ Ico 1 (Q+1) ∧ L < Q+1-m ∧
          (∀ q : ℕ, q.Prime → q ∣ m → Q+1-m ≤ q+1) ∧
          (Q-m).Prime ∧ Q-m ∣ m ∧ Q-m ∣ Q ∧
          (∀ b F, Greedy b (Q+1) F → m ∉ F) ∧
          ∀ H : ℕ, Q+1 ≤ 2^H → ∀ U : Finset ℕ, U ⊆ Ico 1 (Q+1) →
            ¬ LocalLink (Q+1) H U m) ∧
        ∀ F : Finset ℕ, weight (Q+1) F ≤ B → C < weight (Q+1) (S \ F) := by
  classical
  obtain ⟨y,M,pos,blocks⟩ := masked_loss (L+1) (by omega) C B
  refine ⟨M,M + 2^((y+1)*(y+1)),pos,?_⟩
  intro Q large dvd
  obtain ⟨S,rules,big⟩ := blocks Q dvd ((Nat.le_add_right M _).trans large)
  refine ⟨S,?_,big⟩
  intro m a
  obtain ⟨r,lo,hi,pr,d,rej⟩ := rules m a
  obtain ⟨u,rough⟩ := mem_filter.mp r
  have dom := mem_Ico.mp u
  have parent : Q-m ∣ Q := by
    simpa only [Nat.sub_add_cancel (by omega : m ≤ Q)] using dvd_add dvd_rfl d
  refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by omega,?_,pr,d,parent,rej,?_⟩
  · intro q pq dq
    rcases rough with e|h
    · exact False.elim (pq.not_dvd_one (e ▸ dq))
    have := h q pq dq
    omega
  · intro H h U valid edge
    have huge : (y+1)*(y+1) < H :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (lt_of_lt_of_le (show 2^((y+1)*(y+1)) < Q+1 by omega) h)
    have small : Q+1-m ≤ y+1 := by omega
    exact (not_le_of_gt huge) ((link_age valid edge).trans (Nat.mul_le_mul small small))

end Erdos460.IntermediateLoss
#print axioms Erdos460.IntermediateLoss.link_age
#print axioms Erdos460.IntermediateLoss.linear_parent
#print axioms Erdos460.IntermediateLoss.linear_vanishing
#print axioms Erdos460.IntermediateLoss.admissible_linear_vanishing
#print axioms Erdos460.IntermediateLoss.unlinked_rejections
