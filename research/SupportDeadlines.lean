import AcquisitionFixedPoint

/-! Exact finite support deadlines for the strict anchored Erdős 460 scan.
The hypotheses describe the genuine acquisition ledger. No analytic input,
probabilistic assumption, modified history, or asymptotic assertion is used. -/
namespace Erdos460.SupportDeadlines
open Erdos460.Acquisition

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def LateSupport (tau : Nat → Nat) (b m : Nat) : Prop :=
  ∀ p, Prime p → p ∣ m → b ≤ tau p

/-- Prime support inclusion permits powers; it is weaker than divisibility. -/
def SupportedBy (m x : Nat) : Prop :=
  ∀ p, Prime p → p ∣ m → p ∣ x

theorem prime_coprime_ne {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) : Nat.Coprime p q := by
  apply (coprime_iff_no_common_prime (by have := hp.1; omega : 0 < p)).mpr
  intro r hr hrp hrq
  have ep : r = p := (hp.2 r hrp).resolve_left (by have := hr.1; omega)
  have eq : r = q := (hq.2 r hrq).resolve_left (by have := hr.1; omega)
  exact hne (ep.symm.trans eq)

/-- All prime factors of the nonunit multiplier are still future. Therefore
the exceptional prime was acquired a full period before this occurrence. -/
theorem exceptional_cofactor_period {n a d q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (ha : a < n) (hd : 1 < d) (hq : Prime q)
    (hfactor : n-a = q*d)
    (hfuture : ∀ p, Prime p → p ∣ d → a < tau p) :
    tau q + q ≤ a := by
  obtain ⟨p,hp,hpd⟩ := prime_factor hd
  have hpm : p ∣ n-a := by
    rw [hfactor]
    exact Nat.dvd_trans hpd ⟨q,Nat.mul_comm q d⟩
  obtain ⟨r,hr,_hrne,hrm,hrt,hrgap⟩ :=
    delayed_gap h ha hp hpm (hfuture p hp hpd)
  have he : r = q := by
    by_cases hrq : r = q
    · exact hrq
    · have hrd : r ∣ d := by
        rw [hfactor] at hrm
        exact (prime_coprime_ne hr hq hrq).dvd_of_dvd_mul_left hrm
      have hh := hfuture r hr hrd
      omega
  subst r
  omega

theorem late_support_prime_deadline {n b d q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hd : 1 < d) (hq : Prime q)
    (hprod : d*q ≤ n) (hbefore : n-d*q < b)
    (hsupport : LateSupport tau b d) :
    tau q + q ≤ n-d*q := by
  have hpositive : 0 < d*q :=
    Nat.mul_pos (by omega) (by have := hq.1; omega)
  have ha : n-d*q < n := by omega
  apply exceptional_cofactor_period h ha hd hq
  · have he : n-(n-d*q) = d*q := by omega
    rw [he,Nat.mul_comm d q]
  · intro p hp hpd
    have hh := hsupport p hp hpd
    omega

/-- Small arithmetic core: if a positive divisible gap cannot be any of
the first R-1 positive multiples, it is at least the R-th multiple. -/
theorem multiple_gap_barrier {q a t R : Nat}
    (ht : t < a) (hgap : q ∣ a-t)
    (hblocked : ∀ j, 0 < j → j < R → j*q ≤ a → t ≠ a-j*q) :
    t + R*q ≤ a := by
  obtain ⟨j,hj⟩ := hgap
  have hje : a-t = j*q := by simpa [Nat.mul_comm] using hj
  have hj0 : 0 < j := by
    by_cases hz : j = 0
    · subst j
      simp only [Nat.zero_mul] at hje
      omega
    · omega
  have hjq : j*q ≤ a := by omega
  have hteq : t = a-j*q := by omega
  have hR : R ≤ j := by
    by_cases hh : R ≤ j
    · exact hh
    · exact False.elim (hblocked j hj0 (by omega) hjq hteq)
  have hmul := Nat.mul_le_mul_right q hR
  omega

/-- Any already acquired prime obeys the cofactor-run barrier. No condition
on the initial multiplier's prime support is needed. This version applies
directly to actual earlier blocking primes in a greedy rejection edge. -/
theorem acquired_prime_corridor {n a b d q R : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (ha : a < n) (hq : Prime q)
    (hfactor : n-a = q*d) (ht : tau q < a) (hab : a ≤ b)
    (hcorridor : ∀ j, 0 < j → j < R →
      ∃ p, Prime p ∧ p ∣ d+j ∧ b ≤ tau p) :
    tau q + R*q ≤ a := by
  have hbase : n-a = d*q := by rw [hfactor,Nat.mul_comm q d]
  have hqm : q ∣ n-a := by
    rw [hfactor]
    exact Nat.dvd_mul_right _ _
  have hqo := h.incidence q hq (by omega : tau q < n)
  have hgap := Nat.dvd_sub hqo hqm
  rw [show n-tau q-(n-a) = a-tau q by omega] at hgap
  apply multiple_gap_barrier ht hgap
  intro j hj hjR hjq he
  obtain ⟨p,hp,hpco,hpt⟩ := hcorridor j hj hjR
  have hvalue : n-tau q = (d+j)*q := by
    rw [he,Nat.add_mul]
    omega
  have hpowner : p ∣ n-tau q := by
    rw [hvalue]
    exact Nat.dvd_trans hpco (Nat.dvd_mul_right _ _)
  have hsync := h.synchrony q p hq hp (by omega) hpowner
  omega

/-- A run of cofactor slots, each carrying some still-future prime, prevents
the exceptional prime from being owned in any of those slots. This amplifies
the first-period deadline by R complete periods. The run is an explicit finite
hypothesis, not an assumption that such runs always exist. -/
theorem late_support_prime_corridor {n b d q R : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hd : 1 < d) (hq : Prime q)
    (hprod : d*q ≤ n) (hbefore : n-d*q < b)
    (hsupport : LateSupport tau b d)
    (hcorridor : ∀ j, 0 < j → j < R →
      ∃ p, Prime p ∧ p ∣ d+j ∧ b ≤ tau p) :
    tau q + R*q ≤ n-d*q := by
  let a := n-d*q
  have hperiod := late_support_prime_deadline h hd hq hprod hbefore hsupport
  change tau q + q ≤ a at hperiod
  have ha : a < n := by
    have hpos : 0 < d*q :=
      Nat.mul_pos (by omega) (by have := hq.1; omega)
    dsimp [a]
    omega
  have ht : tau q < a := by have := hq.1; omega
  have hbase : n-a = d*q := by dsimp [a]; omega
  exact acquired_prime_corridor (b := b) h ha hq
    (by rw [hbase,Nat.mul_comm d q]) ht (by omega) hcorridor

/-- No integer generated entirely from future prime support can lie above
the current mark. The unit is handled separately and is not a prime owner. -/
theorem late_support_barrier {n b m : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : b < n) (hm : m ≤ n)
    (hsupport : LateSupport tau b m) :
    m ≤ n-b := by
  by_cases hm1 : m ≤ 1
  · omega
  · have ha : n-m < n := by omega
    have he : n-(n-m) = m := by omega
    obtain ⟨p,hp,hpm,hpt⟩ := h.coverage (n-m) ha (by omega)
    rw [he] at hpm
    have hh := hsupport p hp hpm
    omega

/-- A selected mark is the maximum at most n generated by its own support. -/
theorem own_support_max {n b m : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hm : m ≤ n)
    (hsupport : SupportedBy m (n-b)) :
    m ≤ n-b := by
  apply late_support_barrier h hb.1 hm
  intro p hp hpm
  exact hb.2 p hp (hsupport p hp hpm)

theorem greedy_own_support_max {n b m : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hb : S b) (hm : m ≤ n)
    (hsupport : SupportedBy m (n-b)) :
    m ≤ n-b := by
  exact own_support_max (schedule_to_ledger (greedy_to_schedule h))
    ((greedy_iff_fresh h b).mp hb) hm hsupport

theorem own_support_prime_deadline {n b d q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hd : 1 < d)
    (hq : Prime q) (hprod : d*q ≤ n) (habove : n-b < d*q)
    (hsupport : SupportedBy d (n-b)) :
    tau q + q ≤ n-d*q := by
  apply late_support_prime_deadline (b := b) h hd hq hprod (by have := hb.1; omega)
  intro p hp hpd
  exact hb.2 p hp (hsupport p hp hpd)

/-- Integer form of a forbidden prime quotient corridor. -/
theorem own_support_prime_window {n b d q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hd : 1 < d)
    (hq : Prime q) (hprod : d*q ≤ n) (habove : n-b < d*q)
    (hsupport : SupportedBy d (n-b)) :
    (d+1)*q ≤ n := by
  have hh := own_support_prime_deadline h hb hd hq hprod habove hsupport
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem prime_of_finite_check {p : Nat} (hp : 1 < p)
    (hf : ∀ d : Fin (p+1), d.val ∣ p → d.val = 1 ∨ d.val = p) :
    Prime p := by
  refine ⟨hp,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by omega : 0 < p) hd
  exact hf ⟨d,by omega⟩ hd

theorem prime2 : Prime 2 := prime_of_finite_check (by decide) (by decide)
theorem prime3 : Prime 3 := prime_of_finite_check (by decide) (by decide)
theorem prime5 : Prime 5 := prime_of_finite_check (by decide) (by decide)
theorem prime7 : Prime 7 := prime_of_finite_check (by decide) (by decide)

theorem greedy_of_finite_check {n : Nat} {S : Nat → Prop}
    (houtside : ∀ d, n ≤ d → ¬ S d)
    (hfinite : ∀ d : Fin n, S d ↔
      ∀ a : Fin d.val, S a → Nat.Coprime (n-d.val) (n-a.val)) :
    Greedy n S := by
  intro d
  by_cases hd : d < n
  · constructor
    · intro hs
      refine ⟨hd,?_⟩
      intro a ha hsa
      exact ((hfinite ⟨d,hd⟩).mp hs) ⟨a,ha⟩ hsa
    · intro hs
      apply (hfinite ⟨d,hd⟩).mpr
      intro a hsa
      exact hs.2 a a.isLt hsa
  · constructor
    · intro hs
      exact False.elim (houtside d (by omega) hs)
    · intro hs
      omega

def offsets4 (a : Nat) : Prop := a=0 ∨ a=1 ∨ a=3
def offsets5 (a : Nat) : Prop := a=0 ∨ a=1 ∨ a=2 ∨ a=4
def offsets8 (a : Nat) : Prop := a=0 ∨ a=1 ∨ a=3 ∨ a=5 ∨ a=7
def offsets13 (a : Nat) : Prop := a=0 ∨ a=1 ∨ a=2 ∨ a=6 ∨ a=8 ∨ a=12
def offsets14 (a : Nat) : Prop := a=0 ∨ a=1 ∨ a=3 ∨ a=5 ∨ a=9 ∨ a=13
def offsets56 (a : Nat) : Prop :=
  a=0 ∨ a=1 ∨ a=3 ∨ a=5 ∨ a=9 ∨ a=13 ∨ a=15 ∨
  a=19 ∨ a=25 ∨ a=27 ∨ a=33 ∨ a=37 ∨ a=43 ∨ a=55

instance : DecidablePred offsets4 := fun a => by unfold offsets4; infer_instance
instance : DecidablePred offsets5 := fun a => by unfold offsets5; infer_instance
instance : DecidablePred offsets8 := fun a => by unfold offsets8; infer_instance
instance : DecidablePred offsets13 := fun a => by unfold offsets13; infer_instance
instance : DecidablePred offsets14 := fun a => by unfold offsets14; infer_instance
instance : DecidablePred offsets56 := fun a => by unfold offsets56; infer_instance

theorem greedy4 : Greedy 4 offsets4 := by
  apply greedy_of_finite_check
  · intro d hd hs; simp only [offsets4] at hs; omega
  · decide
theorem greedy5 : Greedy 5 offsets5 := by
  apply greedy_of_finite_check
  · intro d hd hs; simp only [offsets5] at hs; omega
  · decide
theorem greedy8 : Greedy 8 offsets8 := by
  apply greedy_of_finite_check
  · intro d hd hs; simp only [offsets8] at hs; omega
  · decide
theorem greedy13 : Greedy 13 offsets13 := by
  apply greedy_of_finite_check
  · intro d hd hs; simp only [offsets13] at hs; omega
  · decide
theorem greedy14 : Greedy 14 offsets14 := by
  apply greedy_of_finite_check
  · intro d hd hs; simp only [offsets14] at hs; omega
  · decide
theorem greedy56 : Greedy 56 offsets56 := by
  apply greedy_of_finite_check
  · intro d hd hs; simp only [offsets56] at hs; omega
  · decide

theorem period_sharp_anchor :
    owner 8 offsets8 2 + 2 = 8-3*2 := by
  have hh : owner 8 offsets8 2 = 0 :=
    (owner_spec greedy8 prime2 (by decide : 0 < 8)).mpr ⟨by decide,by decide⟩
  omega

theorem period_sharp_positive :
    owner 13 offsets13 2 = 1 ∧ owner 13 offsets13 2 + 2 = 13-5*2 := by
  have hh : owner 13 offsets13 2 = 1 :=
    (owner_spec greedy13 prime2 (by decide : 1 < 13)).mpr ⟨by decide,by decide⟩
  omega

theorem support27_51 : SupportedBy 27 51 := by
  intro p hp hpd
  by_cases he : p = 3
  · subst p; decide
  · have hc := prime_coprime_ne hp prime3 he
    have h9 : p ∣ 3*3 := hc.dvd_of_dvd_mul_left hpd
    have h3 : p ∣ 3 := hc.dvd_of_dvd_mul_left h9
    have heq : p = 3 := (prime3.2 p h3).resolve_left (by have := hp.1; omega)
    exact False.elim (he heq)

theorem proper_support_example :
    offsets56 5 ∧ SupportedBy 27 (56-5) ∧ ¬ 27 ∣ 56-5 ∧
      owner 56 offsets56 2 + 2 = 56-27*2 := by
  have hh : owner 56 offsets56 2 = 0 :=
    (owner_spec greedy56 prime2 (by decide : 0 < 56)).mpr ⟨by decide,by decide⟩
  exact ⟨by decide,support27_51,by decide,by omega⟩

/-- R=2 is genuinely attainable, and equality is sharp. The multiplier5 is
future at b=5; the intermediate cofactor6 contains the prime3 owned at b=5. -/
theorem corridor_two_sharp :
    LateSupport (owner 14 offsets14) 5 5 ∧
      (∃ p, Prime p ∧ p ∣ 5+1 ∧ 5 ≤ owner 14 offsets14 p) ∧
      owner 14 offsets14 2 + 2*2 = 14-5*2 := by
  have h2 : owner 14 offsets14 2 = 0 :=
    (owner_spec greedy14 prime2 (by decide : 0 < 14)).mpr ⟨by decide,by decide⟩
  have h3 : owner 14 offsets14 3 = 5 :=
    (owner_spec greedy14 prime3 (by decide : 5 < 14)).mpr ⟨by decide,by decide⟩
  have h5 : owner 14 offsets14 5 = 9 :=
    (owner_spec greedy14 prime5 (by decide : 9 < 14)).mpr ⟨by decide,by decide⟩
  refine ⟨?_,⟨3,prime3,by decide,by omega⟩,by omega⟩
  intro p hp hpd
  have he : p = 5 := (prime5.2 p hpd).resolve_left (by have := hp.1; omega)
  subst p
  omega

/-- The unit multiplier permits acquisition at the occurrence itself. -/
theorem unit_boundary :
    offsets8 3 ∧ SupportedBy 1 (8-3) ∧
      owner 8 offsets8 7 = 8-1*7 ∧
      ¬ (owner 8 offsets8 7 + 7 ≤ 8-1*7) := by
  have hh : owner 8 offsets8 7 = 1 :=
    (owner_spec greedy8 prime7 (by decide : 1 < 8)).mpr ⟨by decide,by decide⟩
  refine ⟨by decide,?_,by omega,by omega⟩
  intro p hp hpd
  have he : p = 1 := Nat.dvd_one.mp hpd
  have := hp.1
  omega

/-- Actual n14 history falsifies the prime-window claim with composite q4. -/
theorem composite_cofactor_falsifier :
    offsets14 5 ∧ SupportedBy 3 (14-5) ∧
      14-5 < 3*4 ∧ 3*4 ≤ 14 ∧ 14 < (3+1)*4 := by
  refine ⟨by decide,?_,by decide,by decide,by decide⟩
  intro p _hp hpd
  exact Nat.dvd_trans hpd (by decide : 3 ∣ 14-5)

/-- Replacing strictly future by at-or-after fails at the anchor, n4. -/
theorem weak_future_boundary :
    LateSupport (owner 4 offsets4) 0 2 ∧
      4-0 = 2*2 ∧ ¬ (owner 4 offsets4 2 + 2 ≤ 0) := by
  refine ⟨?_,by decide,?_⟩
  · intro p _hp _hpd; omega
  · omega

/-- Same failure at a positive selected offset, n5. -/
theorem weak_future_positive :
    LateSupport (owner 5 offsets5) 1 2 ∧
      5-1 = 2*2 ∧ ¬ (owner 5 offsets5 2 + 2 ≤ 1) := by
  have hh : owner 5 offsets5 2 = 1 :=
    (owner_spec greedy5 prime2 (by decide : 1 < 5)).mpr ⟨by decide,by decide⟩
  refine ⟨?_,by decide,by omega⟩
  intro p hp hpd
  have he : p = 2 := (prime2.2 p hpd).resolve_left (by have := hp.1; omega)
  subst p
  omega

theorem nonunit_prime_product_minimum {n d q : Nat}
    (hd : 1 < d) (hq : Prime q) (hm : d*q ≤ n) : 4 ≤ n := by
  have hh := Nat.mul_le_mul (by omega : 2 ≤ d) (by have := hq.1; omega : 2 ≤ q)
  omega

#print axioms exceptional_cofactor_period
#print axioms late_support_prime_deadline
#print axioms multiple_gap_barrier
#print axioms acquired_prime_corridor
#print axioms late_support_prime_corridor
#print axioms late_support_barrier
#print axioms own_support_max
#print axioms greedy_own_support_max
#print axioms own_support_prime_deadline
#print axioms own_support_prime_window
#print axioms prime_of_finite_check
#print axioms greedy_of_finite_check
#print axioms greedy4
#print axioms greedy5
#print axioms greedy8
#print axioms greedy13
#print axioms greedy14
#print axioms greedy56
#print axioms period_sharp_anchor
#print axioms period_sharp_positive
#print axioms proper_support_example
#print axioms corridor_two_sharp
#print axioms unit_boundary
#print axioms composite_cofactor_falsifier
#print axioms weak_future_boundary
#print axioms weak_future_positive
#print axioms nonunit_prime_product_minimum

end Erdos460.SupportDeadlines

