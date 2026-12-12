import NegativeWheel

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.NegativeWheel
open Acquisition IntegerResidue

/-- Agreement outside a fixed wheel, with no restrictions at its prime factors. -/
def WeakAgreement (n r M D : Nat) : Prop :=
  0 < M ∧ ∀ q, Prime q → q ≤ D → ¬ q ∣ M → q ∣ n+r

private theorem normalize_prime_dvd_product {p a b : Nat} (hp : Prime p)
    (hd : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · have hc : Nat.Coprime p a := by
      change Nat.gcd p a = 1
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h|h
      · exact h
      · exact False.elim (ha (h ▸ Nat.gcd_dvd_right p a))
    exact Or.inr (hc.dvd_of_dvd_mul_left hd)

/-- Strip common prime factors from the wheel. Every prime factor not
dividing N survives, even when M has repeated factors. No factorization
or squarefree hypothesis is needed. -/
theorem exists_coprime_divisor (N M : Nat) (hM : 0<M) :
    ∃ K, 0<K ∧ K ∣ M ∧ Nat.Coprime N K ∧
      ∀ p, Prime p → p ∣ M → ¬ p ∣ N → p ∣ K := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases hc : Nat.Coprime N M
    · exact ⟨M,hM,Nat.dvd_refl M,hc,fun _ _ h _ => h⟩
    · have hg0 := Nat.gcd_pos_of_pos_right N hM
      change Nat.gcd N M ≠ 1 at hc
      obtain ⟨q,hq,hqg⟩ := prime_factor (by omega : 1<Nat.gcd N M)
      have hqN := Nat.dvd_trans hqg (Nat.gcd_dvd_left N M)
      have hqM := Nat.dvd_trans hqg (Nat.gcd_dvd_right N M)
      obtain ⟨t,ht⟩ := hqM
      have ht0 : 0<t := by
        by_cases h0 : t=0
        · simp [h0] at ht
          omega
        · omega
      have htwo : 2*t≤q*t :=
        Nat.mul_le_mul_right t (by have := hq.1; omega)
      have htM : t<M := by omega
      obtain ⟨K,hK,hKt,hcop,hkeep⟩ := ih t htM ht0
      have htdiv : t ∣ M := ⟨q,by simpa [Nat.mul_comm] using ht⟩
      refine ⟨K,hK,Nat.dvd_trans hKt htdiv,hcop,?_⟩
      intro p hp hpM hpN
      have hpt : p ∣ t := by
        rw [ht] at hpM
        rcases normalize_prime_dvd_product hp hpM with h|h
        · rcases hq.2 p h with h1|heq
          · have := hp.1
            omega
          · subst p
            exact False.elim (hpN hqN)
        · exact h
      exact hkeep p hp hpt hpN

/-- Uncontrolled exceptional residues can be absorbed by a smaller wheel
at the same endpoint and with the same cutoff. -/
theorem agreement_normalize {n r M D : Nat}
    (hw : WeakAgreement n r M D) (_hr : 0<r) :
    ∃ K, K≤M ∧ Agreement n r K D := by
  obtain ⟨K,hK,hKM,hcop,hkeep⟩ := exists_coprime_divisor (n+r) M hw.1
  refine ⟨K,Nat.le_of_dvd hw.1 hKM,hK,hcop,?_⟩
  intro q hq hqD hqK
  by_cases hqN : q ∣ n+r
  · exact hqN
  · have hqM : ¬ q ∣ M := by
      intro h
      exact hqK (hkeep q hq h hqN)
    exact hw.2 q hq hqD hqM

/-- The full canonical-owner conclusion survives arbitrary residues at
the fixed wheel primes. The original M still bounds every multiplier. -/
theorem weak_canonical_owner {n r M D p : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hw : WeakAgreement n r M D)
    (hr : 0<r) (hp : Prime p) (hrp : r<p) (hMp : M<p)
    (hD : M*p≤D) (hn : D<n) :
    ∃ k, S (owner n S p) ∧ 0<owner n S p ∧ owner n S p<n ∧
      0<k ∧ k≤M ∧ owner n S p+r=k*p ∧ owner n S p≤M*p-r := by
  obtain ⟨K,hKM,hwK⟩ := agreement_normalize hw hr
  have hprod := Nat.mul_le_mul_right p hKM
  obtain ⟨k,hs,he0,hen,hk0,hkK,heq,heb⟩ :=
    canonical_owner hg hwK hr hp hrp (by omega) (by omega) hn
  have hlast := Nat.sub_le_sub_right hprod r
  exact ⟨k,hs,he0,hen,hk0,by omega,heq,by omega⟩

theorem weak_canonical_owner_injective {n r M D p q : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hw : WeakAgreement n r M D) (hr : 0<r)
    (hp : Prime p) (hq : Prime q) (hrp : r<p) (hrq : r<q)
    (hMp : M<p) (hMq : M<q) (hpD : M*p≤D) (hqD : M*q≤D)
    (hn : D<n) (he : owner n S p=owner n S q) : p=q := by
  obtain ⟨i,_,_,_,_,_,hei,_⟩ := weak_canonical_owner hg hw hr hp hrp hMp hpD hn
  obtain ⟨j,_,_,_,hj,hjM,hej,_⟩ := weak_canonical_owner hg hw hr hq hrq hMq hqD hn
  exact factor_injective hp hq hMp hj hjM (by omega)

end Erdos460.NegativeWheel

#print axioms Erdos460.NegativeWheel.exists_coprime_divisor
#print axioms Erdos460.NegativeWheel.agreement_normalize
#print axioms Erdos460.NegativeWheel.weak_canonical_owner
#print axioms Erdos460.NegativeWheel.weak_canonical_owner_injective
