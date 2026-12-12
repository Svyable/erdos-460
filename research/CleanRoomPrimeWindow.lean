import Init

set_option autoImplicit false
namespace Erdos460PrimeWindow

/-- An independent divisor-based primality predicate. -/
def PrimeDiv (p : Nat) : Prop :=
  1 < p ∧ ∀ d, 1 < d → d ∣ p → d = p

/-- Exact anchored greedy schedule, with offset zero selected.
    Pairwise prime exclusion enforces acceptance constraints;
    the rejection witness enforces greedy maximality in scan order. -/
def Schedule (n : Nat) (S : Nat → Prop) : Prop :=
  S 0 ∧
  (∀ a, S a → a < n) ∧
  (∀ a b p, S a → S b → 1 < p → p ∣ n-a → p ∣ n-b → a=b) ∧
  (∀ d, 0 < d → d < n → ¬S d →
    ∃ b p, S b ∧ b < d ∧ 1 < p ∧ p ∣ n-d ∧ p ∣ n-b)

/-- The literal anchored greedy scan as a well-founded relation:
    offset zero is included and every later offset tests all earlier
    selected translates, with the *strict* d<n endpoint. -/
def Run (n d : Nat) : Prop :=
  d < n ∧ (d = 0 ∨ ¬∃ b, ∃ _h : b < d,
    Run n b ∧ ∃ p, 1 < p ∧ p ∣ n-d ∧ p ∣ n-b)
termination_by d

/-- The literal recursive run satisfies both sides of the greedy rule,
    including the requirement that each rejection have a real owner. -/
theorem run_schedule (n : Nat) (hn : 0 < n) :
    Schedule n (Run n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Run]; exact ⟨hn,Or.inl rfl⟩
  · intro a ha
    rw [Run] at ha
    exact ha.1
  · intro a b p ha hb hp hpa hpb
    rcases Nat.lt_trichotomy a b with hab | he | hab
    · have hb' := hb
      rw [Run] at hb'
      rcases hb'.2 with hz | hno
      · omega
      · exact False.elim (hno ⟨a,hab,ha,p,hp,hpb,hpa⟩)
    · exact he
    · have ha' := ha
      rw [Run] at ha'
      rcases ha'.2 with hz | hno
      · omega
      · exact False.elim (hno ⟨b,hab,hb,p,hp,hpa,hpb⟩)
  · intro d hd hdn hnot
    apply Classical.byContradiction
    intro hnone
    apply hnot
    rw [Run]
    refine ⟨hdn,Or.inr ?_⟩
    intro ⟨b,hbd,hb,p,hp,hpd,hpb⟩
    exact hnone ⟨b,p,hb,hbd,hp,hpd,hpb⟩

/-- The integer one has no nonunit divisor. -/
theorem not_divides_one {p : Nat} (hp : 1 < p) : ¬p ∣ 1 := by
  intro h
  have he := Nat.le_of_dvd (by decide : 0 < 1) h
  omega

/-- The first positive offset is forced in every anchored history. -/
theorem one_selected {n : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hn : 1 < n) : S 1 := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨b,p,hb,hb1,hp,hpd,hpb⟩ := hs.2.2.2 1 (by omega) hn hno
  have he : b=0 := by omega
  subst b
  have hdiv : p ∣ n-(n-1) := Nat.dvd_sub hpb hpd
  have hval : n-(n-1) = 1 := by omega
  rw [hval] at hdiv
  exact not_divides_one hp hdiv

/-- A prime divisor exists for every positive nonunit. -/
theorem prime_factor : ∀ m : Nat, 1 < m →
    ∃ p, PrimeDiv p ∧ p ∣ m := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hpr : PrimeDiv m
    · exact ⟨m,hpr,Nat.dvd_refl m⟩
    · have hproper : ∃ d, 1 < d ∧ d ∣ m ∧ d < m := by
        apply Classical.byContradiction
        intro hno
        apply hpr
        refine ⟨hm, ?_⟩
        intro d hd hdm
        by_cases he : d=m
        · exact he
        · have hle := Nat.le_of_dvd (by omega : 0 < m) hdm
          exact False.elim (hno ⟨d,hd,hdm,by omega⟩)
      obtain ⟨d,hd,hdm,hdlt⟩ := hproper
      obtain ⟨p,hp,hpd⟩ := ih d hdlt hd
      exact ⟨p,hp,Nat.dvd_trans hpd hdm⟩

/-- A nonunit divisor of the offset cannot be among the primes
    preloaded into the anchor (the argument uses actual greedy ownership). -/
theorem selected_no_anchor_divisor {n a d : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (ha : S a) (ha0 : 0 < a)
    (hd : 1 < d) (hda : d ∣ a) (hdn : d ∣ n) : False := by
  have hdna : d ∣ n-a := Nat.dvd_sub hdn hda
  have he := hs.2.2.1 0 a d hs.1 ha hd hdn hdna
  omega

/-- A selected positive offset cannot lie in [2,Y] when every
    prime up to Y divides the anchor. -/
theorem selected_above_prefix {n a Y : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (ha : S a) (ha2 : 1 < a) : Y < a := by
  apply Classical.byContradiction
  intro hnot
  have haY : a ≤ Y := by omega
  obtain ⟨p,hp,hpa⟩ := prime_factor a ha2
  have hpY : p ≤ Y :=
    Nat.le_trans (Nat.le_of_dvd (by omega : 0 < a) hpa) haY
  exact selected_no_anchor_divisor hs ha (by omega) hp.1 hpa (hprim p hp hpY)

/-- A selected positive offset is odd when 2 divides the anchor. -/
theorem selected_odd {n a : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (h2n : 2 ∣ n)
    (ha : S a) (ha0 : 0 < a) : a % 2 = 1 := by
  by_cases he : a % 2=0
  · have hda : 2 ∣ a := Nat.dvd_of_mod_eq_zero he
    exact False.elim (selected_no_anchor_divisor hs ha ha0 (by decide) hda h2n)
  · have hm := Nat.mod_lt a (by decide : 0 < 2)
    omega

/-- Every prime greater than the prime-loaded prefix Y>=2 is odd. -/
theorem large_prime_odd {Y p : Nat}
    (hY : 2 ≤ Y) (hp : PrimeDiv p) (hpy : Y < p) : p % 2 = 1 := by
  by_cases he : p % 2=0
  · have h2div : 2 ∣ p := Nat.dvd_of_mod_eq_zero he
    have hp2 := hp.2 2 (by decide) h2div
    omega
  · have hm := Nat.mod_lt p (by decide : 0 < 2)
    omega

/-- An odd divisor >Y cannot divide a positive even difference <2Y.
    This is the geometric fact that prohibits a second positive owner. -/
theorem odd_divisor_even_short {Y p d : Nat}
    (hpY : Y < p) (hpo : p % 2 = 1)
    (hd0 : 0 < d) (hde : d % 2 = 0)
    (hdY : d < 2*Y) (hpd : p ∣ d) : False := by
  obtain ⟨k,hk⟩ := hpd
  have hkpos : 0 < k := by
    by_cases hz : k=0
    · subst k
      simp at hk
      omega
    · omega
  have hklt : k < 2 := by
    apply Classical.byContradiction
    intro hnot
    have hlow := Nat.mul_le_mul_left p (by omega : 2 ≤ k)
    omega
  have hkone : k=1 := by omega
  subst k
  simp only [Nat.mul_one] at hk
  omega

/-- Odd prime divisors of an even difference at most 3Y must occupy
    exactly the double stride, not a freely assignable CRT class. -/
theorem odd_divisor_double_stride {Y p d : Nat}
    (hpY : Y < p) (hpo : p % 2 = 1)
    (hd0 : 0 < d) (hde : d % 2 = 0)
    (hdY : d < 3*Y) (hpd : p ∣ d) : d = 2*p := by
  obtain ⟨k,hk⟩ := hpd
  have hkpos : 0 < k := by
    by_cases hz : k=0
    · subst k
      simp at hk
      omega
    · omega
  have hklt : k < 3 := by
    apply Classical.byContradiction
    intro hnot
    have hlow := Nat.mul_le_mul_left p (by omega : 3 ≤ k)
    omega
  have hkone_or_two : k=1 ∨ k=2 := by omega
  rcases hkone_or_two with he | he
  · subst k
    simp only [Nat.mul_one] at hk
    omega
  · subst k
    omega

/-- An earlier prime witness for a prime offset q not dividing n
    cannot be among the anchor primes <=Y. -/
theorem witness_above_prefix {n q p Y : Nat}
    (hprim : ∀ r, PrimeDiv r → r ≤ Y → r ∣ n)
    (hq : PrimeDiv q) (_hqY : Y < q) (hqn : q ≤ n)
    (hnq : ¬q ∣ n)
    (hp : PrimeDiv p) (hpd : p ∣ n-q) : Y < p := by
  apply Classical.byContradiction
  intro hnot
  have hpY : p ≤ Y := by omega
  have hpn := hprim p hp hpY
  have hpq : p ∣ q := by
    have hh := Nat.dvd_sub hpn hpd
    rw [Nat.sub_sub_self hqn] at hh
    exact hh
  have he := hq.2 p hp.1 hpq
  exact hnq (he ▸ hpn)

/-- No selected owner b>=2 can reject a prime offset q<=3Y
    if the anchor contains all primes <=Y and q does not divide n.
    The proof uses the *actual earlier selected b*, parity, and one
    common integer n; no free blocker-label assignment is permitted. -/
theorem no_late_owner_in_prime_window {n Y q b d : Nat}
    {S : Nat → Prop} (hs : Schedule n S)
    (hY : 2 ≤ Y) (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hq : PrimeDiv q) (hqY : Y < q) (hq3 : q ≤ 3*Y)
    (hqn : q < n) (hnq : ¬q ∣ n)
    (hb : S b) (hb2 : 1 < b) (hbq : b < q)
    (hd : 1 < d) (hdnq : d ∣ n-q) (hdnb : d ∣ n-b) : False := by
  obtain ⟨r,hr,hrd⟩ := prime_factor d hd
  have hrnq : r ∣ n-q := Nat.dvd_trans hrd hdnq
  have hrnb : r ∣ n-b := Nat.dvd_trans hrd hdnb
  have hrY := witness_above_prefix hprim hq hqY
    (Nat.le_of_lt hqn) hnq hr hrnq
  have h2n : 2 ∣ n := hprim 2 ⟨by decide,by
    intro x hx hxd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hxd
    omega⟩ (by omega)
  have hbY := selected_above_prefix hs hprim hb hb2
  have hbo := selected_odd hs h2n hb (by omega)
  have hqo := large_prime_odd hY hq hqY
  have hro := large_prime_odd hY hr hrY
  have hgap : (n-b)-(n-q) = q-b := by omega
  have hdiv : r ∣ q-b := by
    rw [←hgap]
    exact Nat.dvd_sub hrnb hrnq
  have heven : (q-b)%2 = 0 := by omega
  have hsmall : q-b < 2*Y := by omega
  exact odd_divisor_even_short hrY hro (by omega) heven hsmall hdiv

/-- The sole surviving positive owner in the short prime window is 1.
    Its prime factor must be at the doubled stride q=2p+1. -/
theorem short_prime_rejection_necessary {n Y q : Nat}
    {S : Nat → Prop} (hs : Schedule n S)
    (hY : 2 ≤ Y) (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hq : PrimeDiv q) (hqY : Y < q) (hq3 : q ≤ 3*Y)
    (hqn : q < n) (hnq : ¬q ∣ n) (hnot : ¬S q) :
    ∃ p, PrimeDiv p ∧ Y < p ∧ p ∣ n-1 ∧ q = 2*p+1 := by
  obtain ⟨b,d,hb,hbq,hd,hdb,hdb'⟩ :=
    hs.2.2.2 q (by omega) hqn hnot
  obtain ⟨p,hp,hpd⟩ := prime_factor d hd
  have hpnq : p ∣ n-q := Nat.dvd_trans hpd hdb
  have hpnb : p ∣ n-b := Nat.dvd_trans hpd hdb'
  have hpY := witness_above_prefix hprim hq hqY
    (Nat.le_of_lt hqn) hnq hp hpnq
  by_cases hbzero : b = 0
  · subst b
    have hpn : p ∣ n := by simpa using hpnb
    have hpq : p ∣ q := by
      have hh := Nat.dvd_sub hpn hpnq
      rw [Nat.sub_sub_self (Nat.le_of_lt hqn)] at hh
      exact hh
    have hpe := hq.2 p hp.1 hpq
    exact False.elim (hnq (hpe ▸ hpn))
  by_cases hbone : b = 1
  · subst b
    have hpdiff : p ∣ q-1 := by
      have hh := Nat.dvd_sub hpnb hpnq
      have he : (n-1)-(n-q) = q-1 := by omega
      rw [he] at hh
      exact hh
    have hpodd := large_prime_odd hY hp hpY
    have hqodd := large_prime_odd hY hq hqY
    have hdeven : (q-1)%2=0 := by omega
    have hdouble := odd_divisor_double_stride hpY hpodd
      (by omega : 0 < q-1) hdeven (by omega : q-1 < 3*Y) hpdiff
    exact ⟨p,hp,hpY,hpnb,by omega⟩
  · have hb2 : 1 < b := by omega
    exact False.elim (no_late_owner_in_prime_window hs hY hprim
      hq hqY hq3 hqn hnq hb hb2 hbq hd hdb hdb')

/-- A real positive owner at offset one blocks every later offset
    2p+1 when p divides its translated mark n-1. -/
theorem one_claims_double_strides {n q p : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hqn : q < n) (hp : 1 < p)
    (hpn1 : p ∣ n-1) (he : q=2*p+1) : ¬S q := by
  intro hsq
  have hs1 := one_selected hs (by omega : 1 < n)
  have hpdiff : p ∣ q-1 := by
    rw [he]
    have hv : (2*p+1)-1= p*2 := by omega
    rw [hv]
    exact Nat.dvd_mul_right p 2
  have hpnq : p ∣ n-q := by
    have hh := Nat.dvd_sub hpn1 hpdiff
    have hv : (n-1)-(q-1) = n-q := by omega
    rw [hv] at hh
    exact hh
  have heq := hs.2.2.1 1 q p hs1 hsq hp hpn1 hpnq
  omega

/-- CLEAN-ROOM WINDOW CLASSIFICATION: all history beyond owner 1
    disappears for prime offsets q in (Y,3Y]. The only exception to
    selection for q∤n is the genuine Sophie-Germain shape 2p+1
    whose p is claimed by offset 1. -/
theorem prime_window_iff {n Y q : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hY : 2 ≤ Y)
    (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hq : PrimeDiv q) (hqY : Y < q) (hq3 : q ≤ 3*Y)
    (hqn : q < n) :
    S q ↔ (¬q ∣ n) ∧
      ¬∃ p, PrimeDiv p ∧ Y < p ∧ p ∣ n-1 ∧ q = 2*p+1 := by
  constructor
  · intro hsq
    have hnq : ¬q ∣ n := by
      intro hdiv
      have hd : q ∣ n-q := Nat.dvd_sub hdiv (Nat.dvd_refl q)
      have he := hs.2.2.1 0 q q hs.1 hsq hq.1 hdiv hd
      omega
    refine ⟨hnq,?_⟩
    intro ⟨p,hp,hpY,hpdiv,he⟩
    exact (one_claims_double_strides hs hqn hp.1 hpdiv he) hsq
  · intro ⟨hnq,hno⟩
    apply Classical.byContradiction
    intro hnot
    exact hno (short_prime_rejection_necessary hs hY hprim hq
      hqY hq3 hqn hnq hnot)

/-- No conditional history hypothesis remains: this is the exact
    anchored greedy recurrence, interpreted at one integer n. -/
theorem canonical_prime_window_iff {n Y q : Nat}
    (hn : 0 < n) (hY : 2 ≤ Y)
    (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hq : PrimeDiv q) (hqY : Y < q) (hq3 : q ≤ 3*Y)
    (hqn : q < n) :
    Run n q ↔ (¬q ∣ n) ∧
      ¬∃ p, PrimeDiv p ∧ Y < p ∧ p ∣ n-1 ∧ q = 2*p+1 :=
  prime_window_iff (run_schedule n hn) hY hprim hq hqY hq3 hqn

/-- A genuine, not a synthetic prime-label, witness: one selected
    offset at n=5,771,315,550 blocks two distinct prime offsets in
    (20,60] through 23 and 29 dividing n-1. -/
theorem crt_two_prime_offsets_rejected :
    ¬ Run 5771315550 47 ∧ ¬ Run 5771315550 59 := by
  have hs := run_schedule 5771315550 (by decide : 0 < 5771315550)
  constructor
  · exact one_claims_double_strides hs (by decide : 47 < 5771315550)
      (by decide : 1 < 23) (by decide : 23 ∣ 5771315550-1)
      (by decide : 47 = 2*23+1)
  · exact one_claims_double_strides hs (by decide : 59 < 5771315550)
      (by decide : 1 < 29) (by decide : 29 ∣ 5771315550-1)
      (by decide : 59 = 2*29+1)

/-- A whole initial interval of primes, not just the first missing
    prime, is forced whenever the anchor contains every prime <=Y.
    Any exceptional q=2p+1 with p>Y lies strictly beyond 2Y+1. -/
theorem first_prime_window_forced {n Y q : Nat}
    (hn : 0 < n) (hY : 2 ≤ Y)
    (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hq : PrimeDiv q) (hqY : Y < q) (hq2 : q ≤ 2*Y+1)
    (hqn : q < n) (hnq : ¬q ∣ n) : Run n q := by
  apply (canonical_prime_window_iff hn hY hprim hq hqY
    (by omega : q ≤ 3*Y) hqn).mpr
  refine ⟨hnq,?_⟩
  intro ⟨p,hp,hpY,hdiv,he⟩
  omega

#print axioms first_prime_window_forced

/-- A concrete anchor divisible by every integer from 2 through 10. -/
theorem all_small_divide_2520 :
    ∀ p, PrimeDiv p → p ≤ 10 → p ∣ 2520 := by
  intro p hp hle
  have hlo : 1 < p := hp.1
  have hcases : p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨
      p=7 ∨ p=8 ∨ p=9 ∨ p=10 := by omega
  rcases hcases with h|h|h|h|h|h|h|h|h
  all_goals subst p
  all_goals decide

theorem prime_11 : PrimeDiv 11 := by
  refine ⟨by decide,?_⟩
  intro d hd hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 11) hdiv
  have hcases : d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 := by omega
  rcases hcases with h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  all_goals subst d
  all_goals first | exact rfl | omega

theorem prime_37 : PrimeDiv 37 := by
  refine ⟨by decide,?_⟩
  intro d hd hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 37) hdiv
  have hcases : d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 ∨ d=16 ∨ d=17 ∨ d=18 ∨ d=19 ∨ d=20 ∨ d=21 ∨ d=22 ∨ d=23 ∨ d=24 ∨ d=25 ∨ d=26 ∨ d=27 ∨ d=28 ∨ d=29 ∨ d=30 ∨ d=31 ∨ d=32 ∨ d=33 ∨ d=34 ∨ d=35 ∨ d=36 ∨ d=37 := by omega
  rcases hcases with h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37
  all_goals subst d
  all_goals first | exact rfl | omega

/-- The least first prime offset beyond Y=10 is genuinely selected
    by the literal recursive anchored scan at n=2520. -/
theorem run_2520_11_selected : Run 2520 11 := by
  apply (canonical_prime_window_iff (by decide : 0 < 2520)
    (by decide : 2 ≤ 10) all_small_divide_2520
    prime_11 (by decide : 10 < 11)
    (by decide : 11 ≤ 3*10) (by decide : 11 < 2520)).mpr
  constructor
  · decide
  · intro ⟨p,hp,hpY,hdiv,he⟩
    omega

/-- The 3Y window is sharp: the actual *selected owner b=11* rejects
    the prime offset q=37>3Y at n=2520 using p=13.
    It is not blocked by owner 1, and q does not divide n. -/
theorem fourY_extension_falsifier :
    PrimeDiv 37 ∧ 3*10 < 37 ∧ 37 ≤ 4*10 ∧
    ¬ (37 ∣ 2520) ∧
    (¬∃ p, PrimeDiv p ∧ 10 < p ∧ p ∣ 2520-1 ∧ 37=2*p+1) ∧
    Run 2520 11 ∧ ¬ Run 2520 37 := by
  refine ⟨prime_37,by decide,by decide,by decide,?_,run_2520_11_selected,?_⟩
  · intro ⟨p,hp,hpY,hdiv,he⟩
    have hp18 : p = 18 := by omega
    subst p
    have hnot : ¬ (18 ∣ 2520-1) := by decide
    exact hnot hdiv
  · intro h37
    have hs := run_schedule 2520 (by decide : 0 < 2520)
    have he := hs.2.2.1 11 37 13 run_2520_11_selected h37
      (by decide : 1 < 13)
      (by decide : 13 ∣ 2520-11)
      (by decide : 13 ∣ 2520-37)
    omega

#print axioms all_small_divide_2520
#print axioms prime_11
#print axioms prime_37
#print axioms run_2520_11_selected
#print axioms fourY_extension_falsifier

#print axioms run_schedule
#print axioms canonical_prime_window_iff
#print axioms crt_two_prime_offsets_rejected

#print axioms no_late_owner_in_prime_window
#print axioms short_prime_rejection_necessary
#print axioms one_claims_double_strides
#print axioms prime_window_iff

#print axioms one_selected
#print axioms prime_factor
#print axioms selected_above_prefix
#print axioms selected_odd
#print axioms large_prime_odd
#print axioms odd_divisor_even_short
#print axioms odd_divisor_double_stride
#print axioms witness_above_prefix

end Erdos460PrimeWindow
