import Init
namespace Erdos460Rigidity
/-- Two near co-owned coprime divisors force a small complementary quotient. -/
theorem quotient_bound {n a p q K : Nat} (ha : a < n) (hc : p.Coprime q)
    (hp : p ∣ n-a) (hq : q ∣ n-a) (hnearP : a ≤ K*p) (hnearQ : a ≤ K*q) :
    ∃ t, 0 < t ∧ n = a + p*q*t ∧ a*a*t ≤ K*K*(n-a) := by
  obtain ⟨t,ht⟩ := hc.mul_dvd_of_dvd_of_dvd hp hq
  have htpos : 0 < t := by
    by_cases hz : t = 0
    · simp [hz] at ht; omega
    · omega
  refine ⟨t,htpos,by omega,?_⟩
  have h1 := Nat.mul_le_mul hnearP hnearQ
  have h2 := Nat.mul_le_mul_right t h1
  rw [ht]
  calc
    a*a*t ≤ (K*p)*(K*q)*t := h2
    _ = K*K*(p*q*t) := by ac_rfl
/-- Three near coprime factors are impossible above the cube-root scale. -/
theorem triple_obstruction {n a p q r K : Nat} (ha : a < n)
    (hc : p.Coprime q) (hrc : (p*q).Coprime r)
    (hp : p ∣ n-a) (hq : q ∣ n-a) (hr : r ∣ n-a)
    (hP : a ≤ K*p) (hQ : a ≤ K*q) (hR : a ≤ K*r) :
    a*a*a ≤ K*K*K*(n-a) := by
  have hd := hrc.mul_dvd_of_dvd_of_dvd (hc.mul_dvd_of_dvd_of_dvd hp hq) hr
  have hle := Nat.le_of_dvd (by omega : 0 < n-a) hd
  calc
    a*a*a ≤ (K*p)*(K*q)*(K*r) := Nat.mul_le_mul (Nat.mul_le_mul hP hQ) hR
    _ = K*K*K*(p*q*r) := by ac_rfl
    _ ≤ K*K*K*(n-a) := Nat.mul_le_mul_left _ hle

/-- Complementary quotient itself is coprime across distinct owners. -/
theorem quotient_exclusive {n a b u v t s : Nat}
    (hc : (n-a).Coprime (n-b)) (ha : n-a = u*t) (hb : n-b = v*s) :
    t.Coprime s := by
  have ht : t ∣ n-a := ⟨u,by rw [ha,Nat.mul_comm]⟩
  have hs : s ∣ n-b := ⟨v,by rw [hb,Nat.mul_comm]⟩
  exact hc.coprime_dvd_left ht |>.coprime_dvd_right hs
/-- In a band with a >= A, every complementary quotient is bounded by
    T when K² n < A² (T+1). This is an exact integer cutoff. -/
theorem band_cutoff {n a A K t T : Nat} (ha : A ≤ a)
    (ht : a*a*t ≤ K*K*(n-a)) (hcut : K*K*n < A*A*(T+1)) : t ≤ T := by
  apply Classical.byContradiction
  intro h
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul ha ha) (show T+1 ≤ t by omega)
  have h2 := Nat.mul_le_mul_left (K*K) (Nat.sub_le n a)
  omega
#print axioms band_cutoff
#print axioms quotient_exclusive
#print axioms triple_obstruction
#print axioms quotient_bound
end Erdos460Rigidity
