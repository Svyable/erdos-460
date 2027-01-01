module
prelude
public import RoughCore

/-!
The two classical Sierpiński covers are listed by Cowles and Gamboa
(arXiv:1110.4671, pp. 6–7). Here the exponent runs in reverse modulo 24.
The blocker is strictly below half the individual prime offset.
-/
@[expose] public section
namespace Erdos460.Acquisition.OddCore

variable {c B n t : Nat}

theorem cover_table (hc : c=271129 ∨ c=271577) :
    ∀ r : Fin 24, 1 < Nat.gcd (c+2^r.val) 16777215 ∧
      Nat.gcd (c+2^r.val) 16777215 ≤ 241 := by
  rintro ⟨j,hj⟩
  change 1 < Nat.gcd (c+2^j) 16777215 ∧ Nat.gcd (c+2^j) 16777215 ≤ 241
  have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 := by omega
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl <;> decide +kernel

private theorem pow_add (x y : Nat) : 2^(x+y)=2^x*2^y := by
  induction y with
  | zero => rw [Nat.add_zero,Nat.pow_zero,Nat.mul_one]
  | succ y ih => rw [Nat.add_succ,Nat.pow_succ,ih,Nat.pow_succ,Nat.mul_assoc]

theorem cover_dvd (hc : c=271129 ∨ c=271577) (k : Nat) :
    ∃ d : Nat, 1<d ∧ d≤241 ∧ d ∣ 16777215 ∧ d ∣ c+2^k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k<24
    · have hh := cover_table hc ⟨k,hk⟩
      exact ⟨Nat.gcd (c+2^k) 16777215,hh.1,hh.2,Nat.gcd_dvd_right _ _,Nat.gcd_dvd_left _ _⟩
    obtain ⟨d,hd,hmax,hg,hdv⟩ := ih (k-24) (by omega)
    have ht := Nat.dvd_trans hg (Nat.dvd_mul_right 16777215 (2^(k-24)))
    have hh := Nat.dvd_add hdv ht
    have hpow : 2^k = 16777216*2^(k-24) := by
      have hsum : 24+(k-24)=k := by omega
      have h := pow_add 24 (k-24)
      rw [hsum] at h
      exact h
    exact ⟨d,hd,hmax,hg,by rw [hpow,show c+16777216*2^(k-24) =
      c+2^(k-24)+16777215*2^(k-24) by omega]; exact hh⟩

theorem composite (hc : c=271129 ∨ c=271577) (k : Nat) : ¬Prime (c+2^k) := by
  obtain ⟨d,hd,hmax,_,hdv⟩ := cover_dvd hc k
  intro hp
  have hpow : 0≤2^k := Nat.zero_le _
  have := hp.2 d hdv
  omega

theorem odd_multiple (B : Nat) :
    ∃ m : Nat, m % 2 = 1 ∧ ∀ q : Nat, Prime q → q≠2 → q≤B → q ∣ m := by
  induction B with
  | zero =>
    refine ⟨1,rfl,fun q hq _ hle => ?_⟩
    have := hq.1
    omega
  | succ B ih =>
    obtain ⟨m,hm,hall⟩ := ih
    by_cases h : Prime (B+1) ∧ B+1≠2
    · have ho := odd_prime h.1 h.2
      have hmul : (B+1)*m = 2*(((B+1)/2)*m)+m := by
        have step := congrArg (fun x : Nat => x*m) (show B+1=2*((B+1)/2)+1 by omega)
        change (B+1)*m = (2*((B+1)/2)+1)*m at step
        rw [step,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
      refine ⟨(B+1)*m,by omega,fun q hq hne hle => ?_⟩
      by_cases he : q=B+1
      · subst q; exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_trans (hall q hq hne (by omega)) (Nat.dvd_mul_left _ _)
    · refine ⟨m,hm,fun q hq hne hle => ?_⟩
      by_cases he : q=B+1
      · subst q; exact False.elim (h ⟨hq,hne⟩)
      · exact hall q hq hne (by omega)

theorem realize (hgt : 1<c) (hc : c%2=1) (B N : Nat) :
    ∃ n, N<n ∧ Profile c B n := by
  obtain ⟨m,hm,hall⟩ := odd_multiple B
  have hp : 0<m := by omega
  let k := N+B+1
  have hge := Nat.mul_le_mul_right k hp
  rw [Nat.one_mul] at hge
  refine ⟨c+(m+2*(m*k)),by unfold k at *; omega,hgt,hc,by unfold k at *; omega,by omega,?_⟩
  intro q hq hne hle
  have hd := hall q hq hne hle
  rw [Nat.add_sub_cancel_left]
  exact Nat.dvd_add hd (Nat.dvd_trans (Nat.dvd_trans hd (Nat.dvd_mul_right _ _))
    (Nat.dvd_mul_left _ _))

theorem prime_block (hc : c=271129 ∨ c=271577) (h : Profile c B n)
    (ht : Prime t) (hct : c<t) (htB : t≤B) :
    ¬ t ∣ n ∧ ∃ q, Prime q ∧ q ∣ n-t ∧ 2*q<t := by
  have hn := h.lt
  have hto := odd_prime ht (by omega)
  have hco := h.odd
  refine ⟨?_,?_⟩
  · intro htn
    have hd := Nat.dvd_sub htn (h.dvd t ht (by omega) htB)
    rw [show n-(n-c)=c by omega] at hd
    have := Nat.le_of_dvd (by omega : 0<c) hd
    omega
  · rcases support (t-c) (by omega) with ⟨k,hk⟩|⟨q,hq,hne,hd⟩
    · have eq : t=c+2^k := by omega
      exact False.elim (composite hc k (eq ▸ ht))
    · have hqle := Nat.le_of_dvd (by omega : 0<t-c) (halve hq hne hd (by omega))
      have hdiv := Nat.dvd_sub (h.dvd q hq hne (by omega)) hd
      rw [show n-c-(t-c)=n-t by omega] at hdiv
      exact ⟨q,hq,hdiv,by omega⟩

theorem simultaneous (hc : c=271129 ∨ c=271577) (B N : Nat) :
    ∃ n, N<n ∧ Profile c B n ∧
      (∀ t, Prime t → c<t → t≤B → ¬ t ∣ n ∧ ∃ q, Prime q ∧ q ∣ n-t ∧ 2*q<t) ∧
      ∀ S, Greedy n S → ∀ a, 3*c<a → a≤B →
        (S a ↔ (∃ k : Nat, 0<k ∧ a=c+2^k) ∨ (∃ p, Prime p ∧ c<p ∧ a=c+2*p)) := by
  obtain ⟨n,hn,h⟩ := realize (c:=c) (by omega) (by omega) B N
  exact ⟨n,hn,h,fun _ => prime_block hc h,fun _ g _ => classification h g⟩

#print axioms composite
#print axioms realize
#print axioms prime_block
#print axioms simultaneous
end Erdos460.Acquisition.OddCore
