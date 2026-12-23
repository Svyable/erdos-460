import research.LongReturnTrap
import research.FutureLoad
open Finset
namespace Erdos460.LongReturnTrap
open PowerWindow

/-- A separate fresh prime for each offset, with controlled total height. -/
theorem fresh (Z D : ℕ) (hz : 0 < Z) :
    ∃ f : ℕ → ℕ, ∀ p ≤ D, ∃ q : ℕ, q.Prime ∧ Z < q ∧
      q ≤ Z*2^(D+1) ∧ f q = p := by
  have e : ∀ p : ℕ, ∃ q, Nat.Prime q ∧ Z*2^p < q ∧ q ≤ 2*(Z*2^p) :=
    fun p => Nat.exists_prime_lt_and_le_two_mul _ (by positivity)
  choose r hr using e
  have hi : StrictMono r := by
    apply strictMono_nat_of_lt_succ
    intro p
    apply lt_of_le_of_lt _ (hr (p+1)).2.1
    rw [pow_succ,← mul_assoc,mul_comm _ 2]
    exact (hr p).2.2
  refine ⟨Function.invFun r,?_⟩
  intro p h
  refine ⟨r p,(hr p).1,lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity))
    (hr p).2.1,?_,Function.leftInverse_invFun hi.injective p⟩
  apply (hr p).2.2.trans
  calc
    2*(Z*2^p) ≤ 2*(Z*2^D) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Z (Nat.pow_le_pow_right (by decide : 0 < 2) h))
    _ = Z*2^(D+1) := by ring

noncomputable def future (n p : ℕ) (A : Finset ℕ) :=
  open Classical in A.filter (Link n 0 p)

/-- Count all linked marks, even if the same one is used at other probes. -/
theorem fan {n p Z H B : ℕ} {A : Finset ℕ} (G : Greedy true n A)
    (pn : p < n) (hz : 0 < Z) (hh : 0 < H)
    (size : n ≤ 2^(H*Z)) (room : 2^(H*B) ≤ Z)
    (large : ∀ m ∈ A, m < n-p → ∀ q : ℕ, q.Prime → q ∣ m → q ∣ n-p → Z < q) :
    (B:ℝ) * weight n (future n p A) ≤ 1 := by
  classical
  let S := future n p A
  have ex : ∀ m ∈ S, ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ∣ n-p ∧ Z < q ∧ Z ≤ n-m := by
    intro m hm
    obtain ⟨a,t⟩ := mem_filter.mp hm
    change Link n 0 p m at t
    unfold Link at t
    rw [zero_add] at t
    obtain ⟨q,pr,d,u⟩ := Nat.Prime.not_coprime_iff_dvd.mp t.2
    have z := large m a t.1 q pr d u
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt t.1) (Nat.dvd_sub u d)
    exact ⟨q,pr,d,u,z,by omega⟩
  choose! f hf using ex
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro i hi j hj e
    by_contra ne
    have d := (hf i hi).2.1
    rw [e] at d
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,(hf j hj).1,d,(hf j hj).2.1⟩
      (G.1.2 (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne)
  have bound : B*S.card ≤ Z := by
    apply le_of_mul_le_mul_left _ hh
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← mul_assoc,pow_mul]
    calc
      _ = ∏ _m ∈ S, 2^(H*B) := by simp
      _ ≤ ∏ m ∈ S, f m := prod_le_prod (fun m hm => room.trans (hf m hm).2.2.2.1.le)
      _ ≤ n-p := by
        have eq : (∏ q ∈ S.image f, q) = ∏ m ∈ S, f m := by rw [prod_image inj]
        rw [← eq]
        apply Nat.le_of_dvd (by omega)
        apply prod_primes_dvd
        · intro q h
          obtain ⟨m,hm,rfl⟩ := mem_image.mp h
          exact (hf m hm).1.prime
        · intro q h
          obtain ⟨m,hm,rfl⟩ := mem_image.mp h
          exact (hf m hm).2.2.1
      _ ≤ _ := (Nat.sub_le _ _).trans size
  have w : weight n S ≤ ∑ _m ∈ S, (1:ℝ)/Z := by
    apply sum_le_sum
    intro m hm
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hf m hm).2.2.2.2)
  apply (mul_le_mul_of_nonneg_left w (by positivity : (0:ℝ) ≤ B)).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast bound

end Erdos460.LongReturnTrap
#print axioms Erdos460.LongReturnTrap.fresh
#print axioms Erdos460.LongReturnTrap.fan
