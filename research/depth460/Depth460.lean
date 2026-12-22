import Lean

namespace ErdosGen.Depth460

/-- Every prime divisor of a rough offset exceeds the least missing
prime threshold; `prime` is a parameter to allow core-only replay. -/
def Rough (prime : Nat → Prop) (n a : Nat) : Prop :=
  ∀ q, prime q → q ≤ a → ¬ q ∣ n-a

theorem rough_factor_floor (prime : Nat → Prop) {n a p q : Nat}
    (ha : 0 < a) (hq : prime q) (hqa : q ∣ a)
    (hmin : ∀ r, prime r → r < p → r ∣ n)
    (hr : Rough prime n a) : p ≤ q := by
  by_cases h : q < p
  · exact False.elim (hr q hq (Nat.le_of_dvd ha hqa)
      (Nat.dvd_sub (hmin q hq h) hqa))
  · omega

theorem coprime_factor_floor (prime : Nat → Prop) {n a p q : Nat}
    (hq : prime q) (hpos : ∀ r, prime r → 1 < r) (hqa : q ∣ a)
    (hmin : ∀ r, prime r → r < p → r ∣ n) (hc : Nat.Coprime n a) :
    p ≤ q := by
  by_cases h : q < p
  · have hh : q ∣ Nat.gcd n a := Nat.dvd_gcd (hmin q hq h) hqa
    have hg : Nat.gcd n a = 1 := hc
    rw [hg] at hh
    exact False.elim (by have := Nat.le_of_dvd (by decide : 0 < (1 : Nat)) hh
                         have := hpos q hq
                         omega)
  · omega

theorem member_dvd_product (l : List Nat) {q : Nat} (hq : q ∈ l) :
    q ∣ l.prod := by
  induction l with
  | nil => simp at hq
  | cons a t ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hq with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

theorem depth_budget (p : Nat) (l : List Nat)
    (h : ∀ q ∈ l, p ≤ q) : p^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem a hr))
    calc
      p^(a::t).length = p * p^t.length := by simp [Nat.pow_succ, Nat.mul_comm]
      _ ≤ a * t.prod := Nat.mul_le_mul (h a (by simp)) ht
      _ = (a::t).prod := by simp

theorem rough_depth_budget (prime : Nat → Prop) {n a p : Nat}
    (ha : 0 < a) (hmin : ∀ q, prime q → q < p → q ∣ n)
    (hr : Rough prime n a) (l : List Nat) (hprod : l.prod = a)
    (hprime : ∀ q ∈ l, prime q) : p^l.length ≤ a := by
  rw [←hprod]
  apply depth_budget
  intro q hq
  exact rough_factor_floor prime ha (hprime q hq)
    (hprod ▸ member_dvd_product l hq) hmin hr

/-- For any factorization of a rough offset into primes, an offset
below p^k has fewer than k factors, counted with multiplicity. -/
theorem rough_depth_lt (prime : Nat → Prop) {n a p k : Nat}
    (ha : 0 < a) (hp : 1 ≤ p) (hmin : ∀ q, prime q → q < p → q ∣ n)
    (hr : Rough prime n a) (l : List Nat) (hprod : l.prod = a)
    (hprime : ∀ q ∈ l, prime q) (hlt : a < p^k) : l.length < k := by
  have hb := rough_depth_budget prime ha hmin hr l hprod hprime
  by_cases hk : k ≤ l.length
  · have hpow : p^k ≤ p^l.length := Nat.pow_le_pow_right hp hk
    omega
  · omega

theorem anchored_depth_budget (prime : Nat → Prop) {n a p : Nat}
    (hpos : ∀ q, prime q → 1 < q)
    (hmin : ∀ q, prime q → q < p → q ∣ n)
    (hc : Nat.Coprime n a) (l : List Nat) (hprod : l.prod = a)
    (hprime : ∀ q ∈ l, prime q) : p^l.length ≤ a := by
  rw [←hprod]
  apply depth_budget
  intro q hq
  exact coprime_factor_floor prime (hprime q hq) hpos
    (hprod ▸ member_dvd_product l hq) hmin hc

/-- First attempt at offset n % p rejected because a factor q has an
earlier owner b. The actual scan supplies the two divisibility facts. -/
def FirstBlock (n p q : Nat) : Prop :=
  0 < p ∧ 0 < q ∧ ∃ b < n%p, q ∣ n - n%p ∧ q ∣ n%p - b

theorem first_block_halves {n p q : Nat} (h : FirstBlock n p q) :
    q < p ∧ 2*(n%q) < n%p := by
  obtain ⟨hp,hq,b,hb,hd1,hd2⟩ := h
  let r := n % p
  have hrp : r < p := Nat.mod_lt _ hp
  have hrn : r ≤ n := Nat.mod_le _ _
  have hqle : q ≤ r-b := Nat.le_of_dvd (by omega) hd2
  have hqr : q ≤ r := by omega
  obtain ⟨t,ht⟩ := hd1
  have hn : n = r + q*t := by omega
  have he : n%q = r%q := by
    calc n%q = (r+q*t)%q := congrArg (fun z => z%q) hn
      _ = r%q := by simp [Nat.add_mod]
  have hdiv : 0 < r/q := Nat.div_pos hqr hq
  have hm : q * 1 ≤ q * (r/q) := Nat.mul_le_mul_left q hdiv
  have hrem := Nat.mod_lt r hq
  have hdecomp := Nat.mod_add_div r q
  constructor
  · omega
  · rw [he]
    change 2*(r%q) < r
    omega

inductive BlockerChain (n : Nat) : Nat → Nat → Nat → Prop where
  | stop (p) : BlockerChain n p p 0
  | step {p q r k} : FirstBlock n p q → BlockerChain n q r k →
      BlockerChain n p r (k+1)

theorem chain_power_budget {n p q k : Nat} (h : BlockerChain n p q k) :
    2^k*(n%q) ≤ n%p := by
  induction h with
  | stop p => simp
  | @step p q r k hstep hchain ih =>
    have hh := (first_block_halves hstep).2
    calc
      2^(k+1)*(n%r) = 2*(2^k*(n%r)) := by
        simp [Nat.pow_succ, Nat.mul_left_comm,Nat.mul_comm]
      _ ≤ 2*(n%q) := Nat.mul_le_mul_left 2 ih
      _ ≤ n%p := Nat.le_of_lt hh

theorem positive_root_depth_budget {n p q k : Nat}
    (h : BlockerChain n p q k) (hq : 0 < n%q) :
    2^k ≤ n%p := by
  have h1 := chain_power_budget h
  have h2 := Nat.mul_le_mul_left (2^k) hq
  simpa using Nat.le_trans h2 h1

/-- Even a coprime starting offset can descend to the anchor. The
selected-owner facts for the literal greedy scan are a separate adapter. -/
theorem anchor_control : FirstBlock 62 17 3 ∧ FirstBlock 62 3 2 ∧
    Nat.Coprime 62 (62%17) ∧ 62%2 = 0 := by
  refine ⟨⟨by decide,by decide,5,by decide,by decide,by decide⟩,
    ⟨by decide,by decide,0,by decide,by decide,by decide⟩,by decide,by decide⟩

#print axioms rough_factor_floor
#print axioms rough_depth_budget
#print axioms rough_depth_lt
#print axioms anchored_depth_budget
#print axioms first_block_halves
#print axioms chain_power_budget
#print axioms positive_root_depth_budget
#print axioms anchor_control

end ErdosGen.Depth460

namespace ErdosGen.Depth460

/-- Divisor definition of primality, used here to avoid a Mathlib
dependency. Its agreement with Mathlib Nat.Prime is standard. -/
def PrimeNat (n : Nat) : Prop :=
  1 < n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

theorem prime_factor_list (a : Nat) (ha : 0 < a) :
    ∃ l : List Nat, l.prod = a ∧ ∀ q ∈ l, PrimeNat q := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a = 1
    · subst a
      exact ⟨[],rfl,by simp⟩
    classical
    by_cases hp : PrimeNat a
    · exact ⟨[a],by simp,by simpa using hp⟩
    have hbad : ¬ ∀ d, d ∣ a → d = 1 ∨ d = a := by
      intro h
      exact hp ⟨by omega,h⟩
    obtain ⟨d,hd⟩ := Classical.not_forall.mp hbad
    have hdvd : d ∣ a := by
      apply Classical.byContradiction
      intro h
      exact hd (fun h' => False.elim (h h'))
    have hda : d ≠ a := fun h => hd (fun _ => Or.inr h)
    have hd1 : d ≠ 1 := fun h => hd (fun _ => Or.inl h)
    have hdle := Nat.le_of_dvd ha hdvd
    have hdlt : d < a := by omega
    obtain ⟨k,hk⟩ := hdvd
    have hdpos : 0 < d := by
      by_cases h : d = 0
      · simp [h] at hk; omega
      · omega
    have hkpos : 0 < k := by
      by_cases h : k = 0
      · simp [h] at hk; omega
      · omega
    have hdl : 1 < d := by omega
    have hkl : 1 < k := by
      by_cases h : k = 1
      · simp [h] at hk; omega
      · omega
    have hka : k < a := by
      rw [hk]
      have h := Nat.mul_lt_mul_of_pos_right hdl hkpos
      simpa using h
    obtain ⟨ld,hld,hpd⟩ := ih d hdlt hdpos
    obtain ⟨lk,hlk,hpk⟩ := ih k hka hkpos
    refine ⟨ld++lk,?_,?_⟩
    · rw [List.prod_append,hld,hlk,←hk]
    · intro q hq
      rcases List.mem_append.mp hq with h | h
      · exact hpd q h
      · exact hpk q h

/-- The exact p² prime-only window, without assuming a precomputed
factorization. The standard PrimeNat definition above is explicit. -/
theorem rough_below_square_prime {n a p : Nat} (ha : 0 < a) (hp : 1 ≤ p)
    (hmin : ∀ q, PrimeNat q → q < p → q ∣ n)
    (hr : Rough PrimeNat n a) (hlt : a < p^2) : a = 1 ∨ PrimeNat a := by
  obtain ⟨l,hl,hpl⟩ := prime_factor_list a ha
  have hlen := rough_depth_lt PrimeNat ha hp hmin hr l hl hpl hlt
  cases l with
  | nil => exact Or.inl hl.symm
  | cons q t =>
    cases t with
    | nil =>
      have hqa : q = a := by simpa using hl
      exact Or.inr (hqa ▸ hpl q (by simp))
    | cons r t =>
      simp at hlen
      omega

#print axioms prime_factor_list
#print axioms rough_below_square_prime
end ErdosGen.Depth460

namespace ErdosGen.Depth460

theorem exists_prime_dvd {a : Nat} (ha : 1 < a) :
    ∃ q, PrimeNat q ∧ q ∣ a := by
  obtain ⟨l,hl,hpl⟩ := prime_factor_list a (by omega)
  cases l with
  | nil =>
    simp at hl hpl
    omega
  | cons q t =>
    exact ⟨q,hpl q (by simp),hl ▸ member_dvd_product (q::t) (by simp)⟩

/-- Exact adapter from the gcd rejection of the first positive residue
to a descending blocking prime. The greedy scan supplies the earlier b. -/
theorem gcd_rejection_first_block {n p b : Nat} (hp : 0 < p)
    (hb : b < n%p) (hr : n%p < n)
    (hbad : ¬ Nat.Coprime (n-n%p) (n-b)) :
    ∃ q, PrimeNat q ∧ FirstBlock n p q := by
  let g := Nat.gcd (n-n%p) (n-b)
  have hg0 : 0 < g := by
    by_cases h : g = 0
    · have hdiv : g ∣ n-n%p := Nat.gcd_dvd_left _ _
      rw [h] at hdiv
      simp at hdiv
      omega
    · omega
  have hg1 : g ≠ 1 := hbad
  obtain ⟨q,hprime,hqd⟩ := exists_prime_dvd (a := g) (by omega)
  have hq1 := Nat.dvd_trans hqd (Nat.gcd_dvd_left (n-n%p) (n-b))
  have hq2 := Nat.dvd_trans hqd (Nat.gcd_dvd_right (n-n%p) (n-b))
  have hd : q ∣ n%p-b := by
    have h := Nat.dvd_sub hq2 hq1
    have e : n-b-(n-n%p) = n%p-b := by omega
    exact e ▸ h
  exact ⟨q,hprime,by exact ⟨hp,by have := hprime.1; omega,b,hb,hq1,hd⟩⟩

/-- A literal finite scan, using the unconditional insertion of 1
from the exact FC convention. This arithmetic control checks the
selected owner for the anchor-termination example. -/
def scan (anchor : Bool) (n : Nat) : Nat → List Nat
  | 0 => if anchor then [0] else []
  | t+1 =>
    let s := scan anchor n t
    if t+1 = 1 ∨ s.all (fun b => decide (Nat.Coprime (n-(t+1)) (n-b))) = true
    then (t+1)::s else s

theorem actual_anchor_control :
    5 ∈ scan true 62 10 ∧ 11 ∉ scan true 62 11 ∧
    2 ∉ scan true 62 2 ∧ 0 ∈ scan true 62 1 ∧
    FirstBlock 62 17 3 ∧ FirstBlock 62 3 2 := by
  exact ⟨by decide,by decide,by decide,by decide,anchor_control.1,anchor_control.2.1⟩

#print axioms gcd_rejection_first_block
#print axioms actual_anchor_control
end ErdosGen.Depth460

namespace ErdosGen.Depth460

theorem scan_mem_le (anchor : Bool) (n t a : Nat)
    (h : a ∈ scan anchor n t) : a ≤ t := by
  induction t with
  | zero =>
    unfold scan at h
    cases anchor <;> simp_all
  | succ t ih =>
    simp only [scan] at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · omega
      · exact Nat.le_trans (ih h) (Nat.le_succ _)
    · exact Nat.le_trans (ih h) (Nat.le_succ _)

/-- A first residue absent at its actual scan deadline has a blocking
prime and a strictly earlier owner, including a possible anchor. -/
theorem scan_rejected_first_block {anchor : Bool} {n p : Nat}
    (hp : 0 < p) (hr1 : 1 < n%p) (hrn : n%p < n)
    (h : n%p ∉ scan anchor n (n%p)) :
    ∃ q, PrimeNat q ∧ FirstBlock n p q := by
  let r := n%p
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (n := r) (by omega)
  have hnmem : t+1 ∉ scan anchor n (t+1) := by
    have h' : r ∉ scan anchor n r := h
    rw [ht] at h'
    exact h'
  have hno : ¬ (t+1 = 1 ∨ (scan anchor n t).all
      (fun b => decide (Nat.Coprime (n-(t+1)) (n-b))) = true) := by
    intro ha
    apply hnmem
    simp only [scan, ha, ite_true, List.mem_cons, true_or]
  have hfalse : (scan anchor n t).all
      (fun b => decide (Nat.Coprime (n-(t+1)) (n-b))) = false :=
    Bool.eq_false_iff.mpr (fun e => hno (Or.inr e))
  obtain ⟨b,hb,hbad⟩ := List.all_eq_false.mp hfalse
  have hb_le := scan_mem_le anchor n t b hb
  apply gcd_rejection_first_block hp (by omega : b < n%p) hrn
  intro hc
  apply hbad
  have heq : n%p = t+1 := ht
  rw [←heq]
  exact decide_eq_true_eq.mpr hc

#print axioms scan_rejected_first_block
end ErdosGen.Depth460

namespace ErdosGen.Depth460

def Terminal (anchor : Bool) (n p : Nat) : Prop :=
  n%p = 0 ∨ n%p ∈ scan anchor n (n%p)

/-- Every first-residue chain has a terminating accepted or zero node;
the strict halving bound applies along the chosen chain. -/
theorem first_attempt_terminates (anchor : Bool) (n p : Nat)
    (hp : 0 < p) (hr : n%p < n) :
    ∃ q k, BlockerChain n p q k ∧ Terminal anchor n q := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases h : Terminal anchor n p
    · exact ⟨p,0,BlockerChain.stop p,h⟩
    classical
    have hzero : n%p ≠ 0 := fun h0 => h (Or.inl h0)
    have hmem : n%p ∉ scan anchor n (n%p) := fun hm => h (Or.inr hm)
    have hr1 : 1 < n%p := by
      by_cases h1 : n%p = 1
      · exfalso
        apply hmem
        rw [h1]
        simp [scan]
      · omega
    obtain ⟨q,hprime,hblock⟩ := scan_rejected_first_block hp hr1 hr hmem
    obtain ⟨hqp,hhalf⟩ := first_block_halves hblock
    have hqpos : 0 < q := hblock.2.1
    have hqr : n%q < n := by omega
    obtain ⟨s,k,hchain,hterm⟩ := ih q hqp hqpos hqr
    exact ⟨s,k+1,BlockerChain.step hblock hchain,hterm⟩

#print axioms first_attempt_terminates
end ErdosGen.Depth460

namespace ErdosGen.Depth460

/-- Even when the terminal is zero, every nonempty chain has at most
one extra step compared with the positive-root logarithmic bound. -/
theorem chain_depth_with_anchor {n p q k : Nat}
    (h : BlockerChain n p q k) (hk : 0 < k) :
    2^(k-1) ≤ n%p := by
  induction h with
  | stop p => omega
  | @step p q r k hblock hchain ih =>
    by_cases hzero : k = 0
    · subst k
      obtain ⟨_,_,b,hb,_,_⟩ := hblock
      simp
      omega
    · have hk' : 0 < k := by omega
      have hi := ih hk'
      have hh := (first_block_halves hblock).2
      have he : k = k-1+1 := by omega
      have hpw : 2^k = 2*(2^(k-1)) := by
        calc 2^k = 2^(k-1+1) := congrArg (fun t => 2^t) he
          _ = 2*(2^(k-1)) := by rw [Nat.pow_succ,Nat.mul_comm]
      have hl := Nat.mul_le_mul_left 2 hi
      rw [show k+1-1=k by omega,hpw]
      omega

#print axioms chain_depth_with_anchor
end ErdosGen.Depth460

namespace ErdosGen.Depth460

theorem anchor_in_scan (n t : Nat) : 0 ∈ scan true n t := by
  induction t with
  | zero => simp [scan]
  | succ t ih =>
    simp only [scan]
    split <;> simp_all

theorem anchored_scan_coprime (n t a : Nat)
    (ha : 0 < a) (han : a < n) (h : a ∈ scan true n t) :
    Nat.Coprime n a := by
  induction t with
  | zero => simp [scan] at h; omega
  | succ t ih =>
    simp only [scan] at h
    split at h
    · rename_i hgate
      rcases List.mem_cons.mp h with h | hm
      · subst a
        rcases hgate with h1 | hall
        · simp [h1]
        · have hcop := decide_eq_true_eq.mp (List.all_eq_true.mp hall 0 (anchor_in_scan n t))
          have hcop' : Nat.gcd (n-(t+1)) n = 1 := by simpa using hcop
          have e : n - (n-(t+1)) = t+1 := by omega
          have hA := Nat.gcd_sub_self_right (m := n-(t+1)) (n := n) (by omega)
          rw [e,hcop'] at hA
          have hB := Nat.gcd_sub_self_left (m := t+1) (n := n) (by omega)
          exact hB.symm.trans hA
      · exact ih hm
    · exact ih h

/-- All selected positive anchored offsets have the same factor-depth cut,
not just the rough ones. -/
theorem anchored_scan_depth (n t a p : Nat) (ha : 0 < a)
    (han : a < n) (h : a ∈ scan true n t)
    (hmin : ∀ q, PrimeNat q → q < p → q ∣ n) :
    ∃ l : List Nat, l.prod = a ∧ (∀ q ∈ l, PrimeNat q) ∧ p^l.length ≤ a := by
  obtain ⟨l,hl,hpl⟩ := prime_factor_list a ha
  exact ⟨l,hl,hpl,anchored_depth_budget PrimeNat
    (fun _ h => h.1) hmin (anchored_scan_coprime n t a ha han h) l hl hpl⟩

#print axioms anchored_scan_coprime
#print axioms anchored_scan_depth
end ErdosGen.Depth460
