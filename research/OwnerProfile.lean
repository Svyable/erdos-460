import SeedRetirement

/-! Same-owner, same-slot profile collisions at one endpoint.
The statements use the exact acquisition ledger. No analytic estimate
or claim of full pointwise divergence is made in this module. -/
namespace Erdos460.OwnerProfile
open Erdos460.Acquisition Erdos460.SeedRetirement

/-- A selected owner cannot already contain a strictly later target prime. -/
theorem late_not_owner_dvd {n b p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p)
    (hlate : b < tau p) : ¬ p ∣ n-b := by
  intro hpd
  have he := ((ledger_to_schedule h).owns p hp b hb.1).mpr ⟨hb,hpd⟩
  omega

/-- Natural-number form of the small determinant identity. -/
theorem profile_balance {n b p r : Nat} (hp : 0 < p)
    (hpr : p ≤ r) (hb : b ≤ n) :
    p*r*(n/p-n/r) + r*(n%p) =
      (r-p)*(n-b) + (p*(n%r) + b*(r-p)) := by
  have hts := Nat.div_le_div_left hpr hp (a:=n)
  have h1 := congrArg (fun z : Nat => r*z) (Nat.div_add_mod n p)
  have h2 := congrArg (fun z : Nat => p*z) (Nat.div_add_mod n r)
  simp only [Nat.mul_add] at h1 h2
  have h3 : r*(p*(n/p)) =
      p*(r*(n/r)) + p*r*(n/p-n/r) := by
    calc
      r*(p*(n/p)) = r*(p*(n/r+(n/p-n/r))) := by
        rw [show n/r+(n/p-n/r)=n/p by omega]
      _ = p*(r*(n/r)) + p*r*(n/p-n/r) := by
        simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]
  have h4 : r*n = p*n+(r-p)*n := by
    rw [← Nat.add_mul, show p+(r-p)=r by omega]
  have h5 : (r-p)*n = (r-p)*(n-b)+(r-p)*b := by
    rw [← Nat.mul_add, show n-b+b=n by omega]
  rw [h3,h4,h5] at h1
  have hc : (r-p)*b = b*(r-p) := Nat.mul_comm _ _
  omega

/-- Vanishing of the determinant would acquire p at the owner. -/
theorem profile_determinant_ne {n b p r : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) :
    p*(n%r)+b*(r-p) ≠ r*(n%p) := by
  intro he
  have hbal := profile_balance (p:=p) (r:=r) (by have := hp.1; omega) (by omega) hb
  have heq : p*r*(n/p-n/r) = (r-p)*(n-b) := by omega
  have hd : p ∣ (r-p)*(n-b) := by
    rw [← heq, Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hs := Nat.dvd_add (Nat.dvd_mul_right p (n-b)) hd
  rw [← Nat.add_mul, show p+(r-p)=r by omega] at hs
  exact hfree ((prime_coprime_distinct hp hr (by omega)).dvd_of_dvd_mul_left hs)

/-- Any common divisor of the owner mark and quotient gap is smaller
than the small determinant envelope, provided p is not already owned. -/
theorem common_modulus_lt {n b p r Q : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) (hM : Q ∣ n-b)
    (hgap : Q ∣ n/p-n/r) :
    Q < p*r+b*(r-p) := by
  have hpp : 0 < p := by have := hp.1; omega
  have hrp : 0 < r := by have := hr.1; omega
  have hbal := profile_balance (p:=p) (r:=r) hpp (by omega) hb
  have hne := profile_determinant_ne hp hr hpr hb hfree
  have hA : p*(n%r)+b*(r-p) < p*r+b*(r-p) := by
    have hh := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hrp) hpp
    omega
  have hB : r*(n%p) < p*r+b*(r-p) := by
    have hh := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hpp) hrp
    rw [Nat.mul_comm r p] at hh
    omega
  by_cases hlt : Q < p*r+b*(r-p)
  · exact hlt
  · have haQ : p*(n%r)+b*(r-p) < Q := by omega
    have hbQ : r*(n%p) < Q := by omega
    have hE := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_left_of_dvd hgap (p*r))
    have hD := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_left_of_dvd hM (r-p))
    have hm := congrArg (fun x : Nat => x%Q) hbal
    have he : r*(n%p) = p*(n%r)+b*(r-p) := by
      simpa only [Nat.add_mod,hE,hD,Nat.zero_add,Nat.mod_mod,
        Nat.mod_eq_of_lt haQ,Nat.mod_eq_of_lt hbQ] using hm
    exact False.elim (hne he.symm)

/-- GCD form, with no chosen list of blocker labels. -/
theorem profile_gcd_lt {n b p r : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) :
    Nat.gcd (n-b) (n/p-n/r) < p*r+b*(r-p) :=
  common_modulus_lt hp hr hpr hb hfree
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

/-- A prime is coprime to a product of different primes. -/
theorem prime_coprime_product {p : Nat} (hp : Prime p) :
    ∀ qs : List Nat, (∀ q ∈ qs, Prime q ∧ p ≠ q) →
      Nat.Coprime p qs.prod
  | [], _ => Nat.coprime_one_right _
  | q::qs,h => by
    simp only [List.prod_cons]
    apply (prime_coprime_distinct hp (h q (by simp)).1 (h q (by simp)).2).mul_right
    exact prime_coprime_product hp qs (fun r hr => h r (by simp [hr]))

/-- Distinct prime incidences combine into one actual modulus. -/
theorem prime_product_dvd {m : Nat} :
    ∀ qs : List Nat, qs.Nodup → (∀ q ∈ qs, Prime q) →
      (∀ q ∈ qs, q ∣ m) → qs.prod ∣ m
  | [], _, _, _ => Nat.one_dvd _
  | q::qs,hn,hp,hd => by
    have hnd := List.nodup_cons.mp hn
    have hq := hp q (by simp)
    have hc : Nat.Coprime q qs.prod := prime_coprime_product hq qs (by
      intro r hr
      refine ⟨hp r (by simp [hr]),?_⟩
      intro he
      subst r
      exact hnd.1 hr)
    simpa only [List.prod_cons] using hc.mul_dvd_of_dvd_of_dvd
      (hd q (by simp))
      (prime_product_dvd qs hnd.2 (fun r hr => hp r (by simp [hr]))
        (fun r hr => hd r (by simp [hr])))

/-- Equal slot indices force a common blocker to divide the quotient gap.
The strict slot bound excludes the zero cofactor. -/
theorem same_slot_gap_dvd {n p r q j : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (hj : j < n/r)
    (hpq : q ∣ cofactor n p j) (hrq : q ∣ cofactor n r j) :
    q ∣ n/p-n/r := by
  have hts := Nat.div_le_div_left hpr hp (a:=n)
  have hd := Nat.dvd_sub hpq hrq
  have he : cofactor n p j-cofactor n r j = n/p-n/r := by
    unfold cofactor
    omega
  rwa [he] at hd

/-- Shared blocker labels owned at b cannot support identical slot profiles
for two late target primes once their product reaches the envelope. -/
theorem same_owner_profile_product_lt {n b p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (slot : Nat → Nat)
    (hslot : ∀ q ∈ qs, slot q < n/r ∧
      q ∣ cofactor n p (slot q) ∧ q ∣ cofactor n r (slot q)) :
    qs.prod < p*r+b*(r-p) := by
  have hbn := hb.1
  have hM : qs.prod ∣ n-b := prime_product_dvd qs hn hprime (by
    intro q hq
    have ho := howner q hq
    have hi := h.incidence q (hprime q hq) (by omega : tau q < n)
    rwa [ho] at hi)
  have hgap : qs.prod ∣ n/p-n/r := prime_product_dvd qs hn hprime (by
    intro q hq
    exact same_slot_gap_dvd (by have := hp.1; omega) (by omega)
      (hslot q hq).1 (hslot q hq).2.1 (hslot q hq).2.2)
  exact common_modulus_lt hp hr hpr (by have := hb.1; omega)
    (late_not_owner_dvd h hb hp hlate) hM hgap

theorem power_le_product (B : Nat) :
    ∀ qs : List Nat, (∀ q ∈ qs, B ≤ q) → B^qs.length ≤ qs.prod
  | [], _ => by simp
  | q::qs,h => by
    have hs := power_le_product B qs (fun r hr => h r (by simp [hr]))
    have hq := h q (by simp)
    simpa only [List.length_cons,List.prod_cons,Nat.pow_succ,Nat.mul_comm] using
      Nat.mul_le_mul hs hq

/-- Exact power form of the common-profile count bound. -/
theorem same_owner_profile_power_lt {n b p r B : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slot : Nat → Nat)
    (hslot : ∀ q ∈ qs, slot q < n/r ∧
      q ∣ cofactor n p (slot q) ∧ q ∣ cofactor n r (slot q)) :
    B^qs.length < p*r+b*(r-p) :=
  Nat.lt_of_le_of_lt (power_le_product B qs hlarge)
    (same_owner_profile_product_lt h hb hp hr hpr hlate qs hn hprime howner slot hslot)

/-- A dyadic target block turns the determinant envelope into O(J P^2). -/
theorem block_envelope {b p r P J : Nat}
    (hp : P < p) (hpP : p ≤ 2*P) (hrP : r ≤ 2*P)
    (hb : b ≤ 2*J*P) :
    p*r+b*(r-p) ≤ (4+2*J)*P*P := by
  have hpr := Nat.mul_le_mul hpP hrP
  have hbr := Nat.mul_le_mul hb (show r-p ≤ P by omega)
  have hfour : (2*P)*(2*P) = 4*(P*P) := by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm P 2 P]
    omega
  have htwo : (2*J*P)*P = (2*J)*(P*P) := by
    simp only [Nat.mul_assoc]
  have hsum : 4*(P*P)+(2*J)*(P*P) = (4+2*J)*P*P := by
    rw [← Nat.add_mul,Nat.mul_assoc]
  rw [hfour] at hpr
  rw [htwo] at hbr
  omega

/-- Shared large labels in a dyadic target block obey a height-free
power cap at the same actual owner and endpoint. -/
theorem same_owner_block_power_lt {n b p r B P J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hPp : P < p) (hpP : p ≤ 2*P) (hrP : r ≤ 2*P)
    (hbP : b ≤ 2*J*P) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slot : Nat → Nat)
    (hslot : ∀ q ∈ qs, slot q < n/r ∧
      q ∣ cofactor n p (slot q) ∧ q ∣ cofactor n r (slot q)) :
    B^qs.length < (4+2*J)*P*P :=
  Nat.lt_of_lt_of_le
    (same_owner_profile_power_lt h hb hp hr hpr hlate qs hn hprime howner hlarge slot hslot)
    (block_envelope hPp hpP hrP hbP)

/-- Equal-slot and late-target hypotheses are substantive. -/
theorem late_target_boundary :
    Nat.gcd (43-1) (43/2-43/3) = 7 ∧
      2*3+1*(3-2) = 7 ∧ 2 ∣ 43-1 := by decide

theorem repeated_label_boundary :
    ([2,2,2,2,2,2,2,2] : List Nat).prod = 256 ∧
      11*13+1*(13-11) = 145 := by decide

#print axioms late_not_owner_dvd
#print axioms profile_balance
#print axioms profile_determinant_ne
#print axioms common_modulus_lt
#print axioms profile_gcd_lt
#print axioms prime_coprime_product
#print axioms prime_product_dvd
#print axioms same_slot_gap_dvd
#print axioms same_owner_profile_product_lt
#print axioms power_le_product
#print axioms same_owner_profile_power_lt
#print axioms block_envelope
#print axioms same_owner_block_power_lt
#print axioms late_target_boundary
#print axioms repeated_label_boundary
end Erdos460.OwnerProfile
