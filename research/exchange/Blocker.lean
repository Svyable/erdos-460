import Lean

set_option autoImplicit false

namespace Erdos460.ExchangeCore

/-- Arithmetic roughness: every nontrivial divisor exceeds the offset.
Transport to the prime-based Erdos460.Rough is a separate obligation. -/
def Rough (m a : Nat) : Prop :=
  ∀ d : Nat, 2 ≤ d → d ∣ m → a < d

/-- Actual finite endpoint sets represented as predicates in [1,n). -/
def Admissible (n : Nat) (A : Nat → Prop) : Prop :=
  (∀ x, A x → 0 < x ∧ x < n) ∧
  ∀ x y, A x → A y → x ≠ y → Nat.gcd x y = 1

/-- Delete all conflicts with R, then insert R.
This preserves admissibility, not the greedy acceptance history. -/
def replace (A R : Nat → Prop) (x : Nat) : Prop :=
  (A x ∧ ∀ m, R m → Nat.gcd m x = 1) ∨ R x

/-- A common divisor larger than the candidate offset forces the
conflicting endpoint to lie below the candidate by a whole divisor step. -/
theorem large_common_divisor_gap {n m x p : Nat}
    (hm : m < n) (hx : x < n) (hne : m ≠ x)
    (hp : n-m < p) (hpm : p ∣ m) (hpx : p ∣ x) :
    n-m+p ≤ n-x := by
  by_cases hxm : x < m
  · have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hxm) (Nat.dvd_sub hpm hpx)
    omega
  · have hmx : m < x := by omega
    have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hmx) (Nat.dvd_sub hpx hpm)
    omega

private theorem gcd_two_le {m x : Nat} (hm : 0 < m)
    (hc : Nat.gcd m x ≠ 1) : 2 ≤ Nat.gcd m x := by
  have hnonzero : Nat.gcd m x ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left m x
    rw [hz, Nat.zero_mul] at hk
    omega
  omega

/-- Every genuine conflict with a rough missing endpoint has offset
strictly larger than twice the insertion offset. -/
theorem rough_conflict_gap {n m x : Nat}
    (hm : 0 < m ∧ m < n) (hx : x < n) (hne : m ≠ x)
    (hr : Rough m (n-m)) (hc : Nat.gcd m x ≠ 1) :
    n-m+Nat.gcd m x ≤ n-x ∧ 2*(n-m) < n-x := by
  have hg := gcd_two_le hm.1 hc
  have hlarge := hr (Nat.gcd m x) hg (Nat.gcd_dvd_left m x)
  have hstep := large_common_divisor_gap hm.2 hx hne hlarge
    (Nat.gcd_dvd_left m x) (Nat.gcd_dvd_right m x)
  exact ⟨hstep, by omega⟩

/-- Rough endpoints are compatible with every later endpoint in value. -/
theorem rough_coprime_above {n m x : Nat}
    (hm : 0 < m ∧ m < n) (hx : x < n) (hmx : m < x)
    (hr : Rough m (n-m)) : Nat.gcd m x = 1 := by
  by_cases hc : Nat.gcd m x = 1
  · exact hc
  · have hg := rough_conflict_gap hm hx (by omega) hr hc
    omega

/-- The insertion family is itself admissible, proved arithmetically. -/
theorem rough_family_admissible {n : Nat} {R : Nat → Prop}
    (hR : ∀ m, R m → 0 < m ∧ m < n ∧ Rough m (n-m)) :
    Admissible n R := by
  constructor
  · intro m hm
    exact ⟨(hR m hm).1, (hR m hm).2.1⟩
  · intro x y hx hy hne
    have hxr := hR x hx
    have hyr := hR y hy
    by_cases hxy : x < y
    · exact rough_coprime_above ⟨hxr.1, hxr.2.1⟩ hyr.2.1 hxy hxr.2.2
    · have hyx : y < x := by omega
      exact (Nat.gcd_comm x y).trans
        (rough_coprime_above ⟨hyr.1, hyr.2.1⟩ hxr.2.1 hyx hyr.2.2)

/-- Actual simultaneous deletion/insertion preserves coprimality.
No admissibility assumption is made about the replacement. -/
theorem replace_admissible {n : Nat} {A R : Nat → Prop}
    (hA : Admissible n A)
    (hR : ∀ m, R m → 0 < m ∧ m < n ∧ Rough m (n-m)) :
    Admissible n (replace A R) := by
  have hr := rough_family_admissible hR
  constructor
  · intro x hx
    rcases hx with ⟨hax, _⟩ | hrx
    · exact hA.1 x hax
    · exact hr.1 x hrx
  · intro x y hx hy hne
    rcases hx with ⟨hax, hcx⟩ | hrx <;>
      rcases hy with ⟨hay, hcy⟩ | hry
    · exact hA.2 x y hax hay hne
    · exact (Nat.gcd_comm x y).trans (hcx y hry)
    · exact hcy x hrx
    · exact hr.2 x y hrx hry hne

/-- Any nontrivial divisor belongs to at most one selected endpoint.
Primality is unnecessary for this injectivity step. -/
theorem selected_divisor_unique {n p x y : Nat} {A : Nat → Prop}
    (hA : Admissible n A) (hp : 2 ≤ p)
    (hx : A x) (hy : A y) (hpx : p ∣ x) (hpy : p ∣ y) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  · have hd := Nat.dvd_gcd hpx hpy
    rw [hA.2 x y hx hy hxy] at hd
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega

/-- The canonical gcd labels of distinct blockers cannot coincide. -/
theorem blocker_gcd_injective {n m x y : Nat} {A : Nat → Prop}
    (hA : Admissible n A) (hm : 0 < m)
    (hx : A x) (hy : A y) (hcx : Nat.gcd m x ≠ 1)
    (he : Nat.gcd m x = Nat.gcd m y) : x = y := by
  apply selected_divisor_unique hA (gcd_two_le hm hcx) hx hy
    (Nat.gcd_dvd_right m x)
  simpa only [he] using Nat.gcd_dvd_right m y

/-- A checkable two-factor support condition. It is an explicit input,
not a theorem claiming automatic factorization into two primes. -/
def TwoFactorSupport (m p q : Nat) : Prop :=
  2 ≤ p ∧ 2 ≤ q ∧ ∀ d, 2 ≤ d → d ∣ m → p ∣ d ∨ q ∣ d

/-- Two-factor support permits at most two distinct blockers. -/
theorem two_support_no_three_blockers {n m p q x y z : Nat} {A : Nat → Prop}
    (hA : Admissible n A) (hm : 0 < m) (hs : TwoFactorSupport m p q)
    (hx : A x) (hy : A y) (hz : A z)
    (hcx : Nat.gcd m x ≠ 1) (hcy : Nat.gcd m y ≠ 1)
    (hcz : Nat.gcd m z ≠ 1) : x = y ∨ x = z ∨ y = z := by
  have classify (u : Nat) (hc : Nat.gcd m u ≠ 1) : p ∣ u ∨ q ∣ u := by
    rcases hs.2.2 (Nat.gcd m u) (gcd_two_le hm hc) (Nat.gcd_dvd_left m u) with hp | hq
    · exact Or.inl (Nat.dvd_trans hp (Nat.gcd_dvd_right m u))
    · exact Or.inr (Nat.dvd_trans hq (Nat.gcd_dvd_right m u))
  by_cases hxy : x = y
  · exact Or.inl hxy
  by_cases hxz : x = z
  · exact Or.inr (Or.inl hxz)
  have hyz : y = z := by
    rcases classify x hcx with hp | hq
    · have qy : q ∣ y := (classify y hcy).resolve_left
        (fun hp' ↦ hxy (selected_divisor_unique hA hs.1 hx hy hp hp'))
      have qz : q ∣ z := (classify z hcz).resolve_left
        (fun hp' ↦ hxz (selected_divisor_unique hA hs.1 hx hz hp hp'))
      exact selected_divisor_unique hA hs.2.1 hy hz qy qz
    · have py : p ∣ y := (classify y hcy).resolve_right
        (fun hq' ↦ hxy (selected_divisor_unique hA hs.2.1 hx hy hq hq'))
      have pz : p ∣ z := (classify z hcz).resolve_right
        (fun hq' ↦ hxz (selected_divisor_unique hA hs.2.1 hx hz hq hq'))
      exact selected_divisor_unique hA hs.1 hy hz py pz
  exact Or.inr (Or.inr hyz)

/-- Denominator-cleared form of 1/b + 1/c < 1/a. -/
theorem reciprocal_pair_numerator_pos {a b c : Nat}
    (hba : 2*a < b) (hca : 2*a < c) : a*(b+c) < b*c := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hab := Nat.mul_lt_mul_of_pos_right hca hb
  have hac := Nat.mul_lt_mul_of_pos_right hba hc
  simp only [Nat.mul_assoc, Nat.mul_comm c b] at hab hac
  rw [Nat.mul_add]
  omega

/-- Actual rough blockers give a strictly positive exchange numerator
against any two conflicts. This is weighted-extremal arithmetic, not a
claim that a greedy scan maximizes the reciprocal sum. -/
theorem two_blocker_exchange_numerator_pos {n m x y : Nat} {A : Nat → Prop}
    (hA : Admissible n A) (hm : 0 < m ∧ m < n) (hmissing : ¬ A m)
    (hr : Rough m (n-m)) (hx : A x) (hy : A y)
    (hcx : Nat.gcd m x ≠ 1) (hcy : Nat.gcd m y ≠ 1) :
    (n-m)*((n-x)+(n-y)) < (n-x)*(n-y) := by
  have hmx : m ≠ x := by
    intro he
    subst x
    exact hmissing hx
  have hmy : m ≠ y := by
    intro he
    subst y
    exact hmissing hy
  exact reciprocal_pair_numerator_pos
    (rough_conflict_gap hm (hA.1 x hx).2 hmx hr hcx).2
    (rough_conflict_gap hm (hA.1 y hy).2 hmy hr hcy).2


/-- The anchored endpoint n is also compatible with every rough endpoint. -/
theorem rough_coprime_anchor {n m : Nat}
    (hm : 0 < m ∧ m < n) (hr : Rough m (n-m)) : Nat.gcd m n = 1 := by
  by_cases hc : Nat.gcd m n = 1
  · exact hc
  · have hg := gcd_two_le hm.1 hc
    have hlarge := hr (Nat.gcd m n) hg (Nat.gcd_dvd_left m n)
    have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hm.2)
      (Nat.dvd_sub (Nat.gcd_dvd_right m n) (Nat.gcd_dvd_left m n))
    omega

/-- A rough endpoint can enter any genuine earlier greedy prefix, including
the anchor. This is a compatibility assertion, not weighted optimality. -/
theorem rough_can_enter_greedy_prefix {n m : Nat} {prefix : Nat → Prop}
    (hm : 0 < m ∧ m < n) (hr : Rough m (n-m))
    (hprefix : ∀ x, prefix x → m < x ∧ x ≤ n) :
    ∀ x, prefix x → Nat.gcd m x = 1 := by
  intro x hx
  have hbounds := hprefix x hx
  by_cases hxn : x = n
  · subst x
    exact rough_coprime_anchor hm hr
  · exact rough_coprime_above hm (by omega) hbounds.1 hr

#print axioms rough_coprime_anchor
#print axioms rough_can_enter_greedy_prefix

#print axioms large_common_divisor_gap
#print axioms rough_conflict_gap
#print axioms rough_family_admissible
#print axioms replace_admissible
#print axioms selected_divisor_unique
#print axioms blocker_gcd_injective
#print axioms two_support_no_three_blockers
#print axioms reciprocal_pair_numerator_pos
#print axioms two_blocker_exchange_numerator_pos

end Erdos460.ExchangeCore

