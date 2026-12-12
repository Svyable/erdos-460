import Init
namespace Causal
/-- A predecessor of a delayed prime owner cannot be blocked by
that prime: the earlier blocker would already own it. -/
theorem predecessor {n a b c p q : Nat}
    (hc : c < b) (hb : b < a) (ha : a < n)
    (hp : p ∣ n-a) (hgap : p ∣ a-b)
    (hq : q ∣ n-c) (hqb : q ∣ n-b)
    (hcop : Nat.Coprime (n-a) (n-c)) (hp2 : 2 ≤ p) :
    p ∣ n-b ∧ q ≠ p ∧ q ∣ b-c := by
  have hpb : p ∣ n-b := by
    rw [show n-b = (n-a)+(a-b) by omega]
    exact Nat.dvd_add hp hgap
  refine ⟨hpb, ?_, ?_⟩
  · intro he
    subst q
    have h := Nat.dvd_gcd hp hq
    rw [hcop] at h
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    omega
  · have h := Nat.dvd_sub hq hqb
    rwa [show n-c-(n-b) = b-c by omega] at h
#print axioms predecessor
end Causal
