import AcquisitionFixedPoint

/-! Finite masks producing a rough-forced owner and uniquely blocked
quarter-rough targets in the exact anchored greedy process. -/
namespace Erdos460.ForcedOwnerMask
open Erdos460.Acquisition

/-- Two consecutive multiples of a prime are impossible. -/
theorem prime_not_dvd_consecutive {q m : Nat} (hq : Prime q)
    (hm : 0 < m) (hd : q ∣ m-1) : ¬ q ∣ m := by
  intro hqm
  have hh := Nat.dvd_sub hqm hd
  have he : m-(m-1)=1 := by omega
  rw [he] at hh
  have hle := Nat.le_of_dvd (by decide : 0 < 1) hh
  have := hq.1
  omega

/-- Absence of prime factors below the offset forces actual selection. -/
theorem rough_forced {n b : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hbn : b < n)
    (hr : ∀ q, Prime q → q ∣ n-b → b < q) : S b := by
  apply (h b).mpr
  refine ⟨hbn, ?_⟩
  intro c hcb hc
  apply (coprime_iff_no_common_prime (by omega : 0 < n-b)).mpr
  intro q hq hqb hqc
  have hd := Nat.dvd_sub hqc hqb
  have he : (n-c)-(n-b)=b-c := by omega
  rw [he] at hd
  have hle := Nat.le_of_dvd (by omega : 0 < b-c) hd
  have hbig := hr q hq hqb
  omega

/-- The small-prime mask makes the prescribed owner genuinely rough. -/
theorem mask_owner_rough {m b K : Nat} (hm : 0 < m) (hb : b ≤ K)
    (hmask : ∀ q, Prime q → q ≤ K → q ∣ m-1) :
    ∀ q, Prime q → q ∣ m → b < q := by
  intro q hq hqm
  by_cases hle : q ≤ b
  · exact False.elim (prime_not_dvd_consecutive hq hm
      (hmask q hq (by omega)) hqm)
  · omega

/-- Every prescribed small prime is excluded from the target mark. -/
theorem small_prime_excluded {m p q : Nat} (hq : Prime q)
    (hp : 0 < p) (hm : 2*p < m)
    (hqm : q ∣ m-1) (hqp : q ∣ p-1) : ¬ q ∣ m-2*p := by
  intro hd
  have h1 := Nat.dvd_sub hqm hd
  have h2 := Nat.dvd_mul_left_of_dvd hqp 2
  have h3 := Nat.dvd_sub h1 h2
  have he : ((m-1)-(m-2*p))-2*(p-1)=1 := by omega
  rw [he] at h3
  have hle := Nat.le_of_dvd (by decide : 0 < 1) h3
  have := hq.1
  omega

/-- The supplied mask leaves only the intended target prime below a. -/
theorem mask_target_prime {m b K p : Nat}
    (hK : 2 ≤ K) (hp : Prime p) (hpK : K < p)
    (hm : 2*p < m)
    (hsmall : ∀ q, Prime q → q ≤ K → q ∣ m-1 ∧ q ∣ p-1)
    (hlarge : ∀ q, Prime q → K < q → q ≤ b+2*p → q ∣ m) :
    ∀ q, Prime q → q ≤ b+2*p → q ∣ m-2*p → q = p := by
  intro q hq hqa hqt
  by_cases hqK : q ≤ K
  · exact False.elim (small_prime_excluded hq
      (by have := hp.1; omega) hm (hsmall q hq hqK).1
      (hsmall q hq hqK).2 hqt)
  · have hqm := hlarge q hq (by omega) hqa
    have hd := Nat.dvd_sub hqm hqt
    have he : m-(m-2*p)=2*p := by omega
    rw [he] at hd
    have hq2 : Nat.Coprime q 2 := by
      apply (coprime_iff_no_common_prime (by have := hq.1; omega : 0 < q)).mpr
      intro r hr hrq hr2
      rcases hq.2 r hrq with he1 | heq
      · have := hr.1
        omega
      · subst r
        have hle := Nat.le_of_dvd (by decide : 0 < 2) hr2
        omega
    have hqp : q ∣ p := hq2.dvd_of_dvd_mul_left hd
    rcases hp.2 q hqp with he1 | heq
    · have := hq.1
      omega
    · exact heq

/-- A target with only one possible small prime has exactly one earlier
selected blocker. This is a statement about the genuine greedy history. -/
theorem unique_earlier_blocker {n a b p : Nat} {S : Nat → Prop}
    (h : Greedy n S) (ha : a < n) (hb : S b) (hba : b < a)
    (hp : Prime p) (hpb : p ∣ n-b) (hpa : p ∣ n-a)
    (hone : ∀ q, Prime q → q ≤ a → q ∣ n-a → q = p) :
    ¬ S a ∧ ∀ c, c < a → S c →
      (¬ Nat.Coprime (n-a) (n-c) ↔ c = b) := by
  have hreject : ¬ S a := by
    intro hs
    have he := unique_owner h hp hs hb hpa hpb
    omega
  refine ⟨hreject, ?_⟩
  intro c hca hc
  constructor
  · intro hbad
    have hgpos := Nat.gcd_pos_of_pos_left (n-c) (by omega : 0 < n-a)
    have hg1 : Nat.gcd (n-a) (n-c) ≠ 1 := hbad
    obtain ⟨q,hq,hqd⟩ := prime_factor (by omega : 1 < Nat.gcd (n-a) (n-c))
    have hqa := Nat.dvd_trans hqd (Nat.gcd_dvd_left (n-a) (n-c))
    have hqc := Nat.dvd_trans hqd (Nat.gcd_dvd_right (n-a) (n-c))
    have hd := Nat.dvd_sub hqc hqa
    have he : (n-c)-(n-a)=a-c := by omega
    rw [he] at hd
    have hle := Nat.le_of_dvd (by omega : 0 < a-c) hd
    have heq := hone q hq (by omega) hqa
    subst q
    exact unique_owner h hp hc hb hqc hpb
  · intro he
    subst c
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpa hpb

/-- One finite mask certifies the owner and the unique target blocker. -/
theorem forced_owner_unique_targets {m b K p : Nat} {S : Nat → Prop}
    (h : Greedy (m+b) S) (hK : 2 ≤ K) (hbK : b ≤ K)
    (hp : Prime p) (hpK : K < p) (hm : 2*p < m)
    (hsmall : ∀ q, Prime q → q ≤ K → q ∣ m-1 ∧ q ∣ p-1)
    (hlarge : ∀ q, Prime q → K < q → q ≤ b+2*p → q ∣ m) :
    S b ∧ ¬ S (b+2*p) ∧
      (∀ q, Prime q → q ∣ (m+b)-(b+2*p) → b+2*p < 4*q) ∧
      ∀ c, c < b+2*p → S c →
        (¬ Nat.Coprime ((m+b)-(b+2*p)) ((m+b)-c) ↔ c = b) := by
  have hmb : (m+b)-b=m := by omega
  have hma : (m+b)-(b+2*p)=m-2*p := by omega
  have hrough := mask_owner_rough (b:=b) (by omega : 0 < m) hbK
    (fun q hq hqK => (hsmall q hq hqK).1)
  have hbs : S b := rough_forced h (by omega) (by simpa only [hmb] using hrough)
  have hpa : p ∣ m-2*p := Nat.dvd_sub
    (hlarge p hp hpK (by omega)) (Nat.dvd_mul_left p 2)
  have hone := mask_target_prime hK hp hpK hm hsmall hlarge
  have hu := unique_earlier_blocker h (a:=b+2*p) (by omega) hbs
    (by have := hp.1; omega) hp
    (by simpa only [hmb] using hlarge p hp hpK (by omega))
    (by simpa only [hma] using hpa)
    (by simpa only [hma] using hone)
  refine ⟨hbs,hu.1,?_,hu.2⟩
  intro q hq hqa
  by_cases hle : q ≤ b+2*p
  · have he := hone q hq hle (by simpa only [hma] using hqa)
    subst q
    omega
  · omega


/-- A common nonzero small-prime residue is enough: no fixed residue 1
or prime-distribution theorem is needed in the finite mask. -/
theorem residue_small_excluded {m p q : Nat}
    (hq : Prime q) (hp : Prime p) (hqp : q < p)
    (hm : 2*p < m) (hres : q ∣ m-p) :
    (¬ q ∣ m) ∧ (¬ q ∣ m-2*p) := by
  have hnp : ¬ q ∣ p := by
    intro hd
    rcases hp.2 q hd with h1 | he
    · have := hq.1
      omega
    · omega
  constructor
  · intro hd
    have hh := Nat.dvd_sub hd hres
    rw [show m-(m-p)=p by omega] at hh
    exact hnp hh
  · intro hd
    have hh := Nat.dvd_sub hres hd
    rw [show (m-p)-(m-2*p)=p by omega] at hh
    exact hnp hh

/-- General residue version of the unique-small-prime mask. -/
theorem residue_mask_target_prime {m b K p : Nat}
    (hK : 2 ≤ K) (hp : Prime p) (hpK : K < p)
    (hm : 2*p < m)
    (hsmall : ∀ q, Prime q → q ≤ K → q ∣ m-p)
    (hlarge : ∀ q, Prime q → K < q → q ≤ b+2*p → q ∣ m) :
    ∀ q, Prime q → q ≤ b+2*p → q ∣ m-2*p → q = p := by
  intro q hq hqa hqt
  by_cases hqK : q ≤ K
  · exact False.elim ((residue_small_excluded hq hp (by omega) hm
      (hsmall q hq hqK)).2 hqt)
  · have hqm := hlarge q hq (by omega) hqa
    have hd := Nat.dvd_sub hqm hqt
    rw [show m-(m-2*p)=2*p by omega] at hd
    have hq2 : Nat.Coprime q 2 := by
      apply (coprime_iff_no_common_prime (by have := hq.1; omega : 0 < q)).mpr
      intro r hr hrq hr2
      rcases hq.2 r hrq with h1 | he
      · have := hr.1
        omega
      · subst r
        have hle := Nat.le_of_dvd (by decide : 0 < 2) hr2
        omega
    have hqp : q ∣ p := hq2.dvd_of_dvd_mul_left hd
    rcases hp.2 q hqp with h1 | he
    · have := hq.1
      omega
    · exact he

/-- The general common-residue mask forces the owner and gives every
target exactly that earlier selected blocker. -/
theorem residue_forced_owner_unique_targets {m b K p : Nat} {S : Nat → Prop}
    (h : Greedy (m+b) S) (hK : 2 ≤ K) (hbK : b ≤ K)
    (hp : Prime p) (hpK : K < p) (hm : 2*p < m)
    (hsmall : ∀ q, Prime q → q ≤ K → q ∣ m-p)
    (hlarge : ∀ q, Prime q → K < q → q ≤ b+2*p → q ∣ m) :
    S b ∧ ¬ S (b+2*p) ∧
      (∀ q, Prime q → q ∣ (m+b)-(b+2*p) → b+2*p < 4*q) ∧
      ∀ c, c < b+2*p → S c →
        (¬ Nat.Coprime ((m+b)-(b+2*p)) ((m+b)-c) ↔ c = b) := by
  have hmb : (m+b)-b=m := by omega
  have hma : (m+b)-(b+2*p)=m-2*p := by omega
  have hrough : ∀ q, Prime q → q ∣ m → b < q := by
    intro q hq hqm
    by_cases hqb : q ≤ b
    · exact False.elim ((residue_small_excluded hq hp (by omega) hm
        (hsmall q hq (by omega))).1 hqm)
    · omega
  have hbs : S b := rough_forced h (by omega) (by simpa only [hmb] using hrough)
  have hpa : p ∣ m-2*p := Nat.dvd_sub
    (hlarge p hp hpK (by omega)) (Nat.dvd_mul_left p 2)
  have hone := residue_mask_target_prime hK hp hpK hm hsmall hlarge
  have hu := unique_earlier_blocker h (a:=b+2*p) (by omega) hbs
    (by have := hp.1; omega) hp
    (by simpa only [hmb] using hlarge p hp hpK (by omega))
    (by simpa only [hma] using hpa)
    (by simpa only [hma] using hone)
  refine ⟨hbs,hu.1,?_,hu.2⟩
  intro q hq hqa
  by_cases hle : q ≤ b+2*p
  · have he := hone q hq hle (by simpa only [hma] using hqa)
    subst q
    omega
  · omega

/-- Once b owns every prime in (K,L], every later selected offset through
L differs from b by a K-smooth integer. -/
theorem mask_smooth_tail_support {n b c K L : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hb : S b) (hc : S c) (hbc : b < c) (hcL : c ≤ L)
    (hmask : ∀ q, Prime q → K < q → q ≤ L → q ∣ n-b) :
    ∀ q, Prime q → q ∣ c-b → q ≤ K := by
  intro q hq hqd
  by_cases hqK : q ≤ K
  · exact hqK
  · have hle := Nat.le_of_dvd (by omega : 0 < c-b) hqd
    have hqb := hmask q hq (by omega) (by omega)
    have hcn := ((h c).mp hc).1
    have hd := Nat.dvd_sub hqb hqd
    rw [show (n-b)-(c-b)=n-c by omega] at hd
    have he := unique_owner h hq hb hc hqb hd
    omega

#print axioms prime_not_dvd_consecutive
#print axioms rough_forced
#print axioms mask_owner_rough
#print axioms small_prime_excluded
#print axioms mask_target_prime
#print axioms unique_earlier_blocker
#print axioms forced_owner_unique_targets
#print axioms residue_small_excluded
#print axioms residue_mask_target_prime
#print axioms residue_forced_owner_unique_targets
#print axioms mask_smooth_tail_support
end Erdos460.ForcedOwnerMask
