import Retry460

namespace ErdosGen.Depth460

def visit (r p k : Nat) := r+p*k

theorem visit_diff {n r p m k : Nat} (he : n = r+p*m) :
    n-visit r p k = p*(m-k) := by
  unfold visit
  rw [he, Nat.add_sub_add_left, Nat.mul_sub_left_distrib]

theorem earlier_visit {r p k b : Nat} (_hp : 0 < p) (hr : r < p)
    (hb : b < visit r p k) (hd : p ∣ visit r p k-b) :
    ∃ j < k, b = visit r p j := by
  obtain ⟨l,hl⟩ := hd
  have hlpos : 0 < l := by
    by_cases e : l=0
    · simp [e] at hl
      omega
    · omega
  have hlk : l ≤ k := by
    by_cases h : l ≤ k
    · exact h
    · have hge := Nat.mul_le_mul_left p (by omega : k+1 ≤ l)
      rw [Nat.mul_succ] at hge
      unfold visit at hl
      omega
  refine ⟨k-l,by omega,?_⟩
  unfold visit at *
  rw [Nat.mul_sub_left_distrib]
  have hh := Nat.mul_le_mul_left p hlk
  omega

theorem distinct_prime_coprime {p q : Nat} (hp : PrimeNat p)
    (hq : PrimeNat q) (hne : q ≠ p) : Nat.Coprime q p := by
  let g := Nat.gcd q p
  rcases hp.2 g (Nat.gcd_dvd_right q p) with h1 | he
  · exact h1
  · have hd : p ∣ q := he ▸ Nat.gcd_dvd_left q p
    rcases hq.2 p hd with h | h
    · have := hp.1
      omega
    · exact False.elim (hne h.symm)

/-- Every rejection before the first successful visit of p has a
different prime blocker dividing the descending quotient m-k. -/
theorem failed_visit_quotient {n r p m k : Nat}
    (hp : PrimeNat p) (hr : r<p) (hr1 : 1<r)
    (he : n=r+p*m) (hkn : visit r p k<n)
    (hfail : ∀ j ≤ k, visit r p j ∉ scan true n (visit r p j)) :
    ∃ q b, PrimeNat q ∧ q ≠ p ∧ q ∣ m-k ∧
      b < visit r p k ∧ b ∈ scan true n b ∧ q ∣ n-b := by
  have ha : 1 < visit r p k := by unfold visit; omega
  obtain ⟨b,hb,hbm,q,hq,hqa,hqb⟩ :=
    rejected_prime_owner ha hkn (hfail k (by omega))
  have hown := (scan_at_deadline true n (visit r p k-1) b (by omega)).mp hbm
  have hne : q ≠ p := by
    intro eq
    subst q
    obtain ⟨j,hjk,hbj⟩ := earlier_visit (by have := hp.1; omega) hr hb hqb
    rw [hbj] at hown
    exact hfail j (by omega) hown
  have hd : q ∣ p*(m-k) := by rw [←visit_diff he]; exact hqa
  have hdiv := (distinct_prime_coprime hp hq hne).dvd_of_dvd_mul_left hd
  have hsum : n-b = (n-visit r p k)+(visit r p k-b) := by omega
  exact ⟨q,b,hq,hne,hdiv,hb,hown,hsum ▸ Nat.dvd_add hqa hqb⟩

/-- Exact two-way transport: a failed prefix of visits is precisely a
descending quotient interval covered by primes with timely owners. -/
theorem failed_prefix_iff {n r p m K : Nat}
    (hp : PrimeNat p) (hr : r<p) (hr1 : 1<r)
    (he : n=r+p*m) (hkn : visit r p K<n) :
    (∀ j ≤ K, visit r p j ∉ scan true n (visit r p j)) ↔
    (∀ k ≤ K, ∃ q b, PrimeNat q ∧ q ≠ p ∧ q ∣ m-k ∧
      b < visit r p k ∧ b ∈ scan true n b ∧ q ∣ n-b) := by
  constructor
  · intro h k hk
    have hv : visit r p k ≤ visit r p K := Nat.add_le_add_left (Nat.mul_le_mul_left p hk) r
    exact failed_visit_quotient (k:=k) hp hr hr1 he (by omega)
      (fun j hj => h j (by omega))
  · intro h k hk
    obtain ⟨q,b,hq,_,hd,hb,hs,ho⟩ := h k hk
    have ha : 1 < visit r p k := by unfold visit; omega
    have hqa : q ∣ n-visit r p k := by
      rw [visit_diff he]
      exact Nat.dvd_trans hd (Nat.dvd_mul_left _ _)
    exact reject_from_owner ha hb hs hq hqa ho

/-- A fixed support of possible used primes supplies an ordinary
Jacobsthal-type obstruction in the quotient coordinate, without
assuming uniform or randomly shifted residues. -/
def OwnSupport (n T q : Nat) : Prop :=
  ∃ b < T, b ∈ scan true n b ∧ q ∣ n-b

theorem failed_interval_covered {n r p m K : Nat}
    (hp : PrimeNat p) (hr : r<p) (hr1 : 1<r)
    (he : n=r+p*m) (hkn : visit r p K<n)
    (hfail : ∀ j ≤ K, visit r p j ∉ scan true n (visit r p j)) :
    ∀ k ≤ K, ∃ q, PrimeNat q ∧ q ≠ p ∧
      q ∣ m-k ∧ OwnSupport n (visit r p K) q := by
  intro k hk
  have hv : visit r p k ≤ visit r p K := Nat.add_le_add_left (Nat.mul_le_mul_left p hk) r
  obtain ⟨q,b,hq,hne,hd,hb,hsel,hob⟩ :=
    failed_visit_quotient (k:=k) hp hr hr1 he (by omega) (fun j hj => hfail j (by omega))
  exact ⟨q,hq,hne,hd,b,by omega,hsel,hob⟩

/-- If one quotient evades every already-used prime other than p,
some visit succeeds by the deadline. -/
theorem quotient_escape {n r p m K k : Nat}
    (hp : PrimeNat p) (hr : r<p) (hr1 : 1<r)
    (he : n=r+p*m) (hkn : visit r p K<n) (hk : k≤K)
    (hfree : ∀ q, PrimeNat q → q ≠ p →
      OwnSupport n (visit r p K) q → ¬ q ∣ m-k) :
    ∃ j ≤ K, visit r p j ∈ scan true n (visit r p j) := by
  apply Classical.byContradiction
  intro h
  have hfail : ∀ j ≤ K, visit r p j ∉ scan true n (visit r p j) :=
    fun j hj hs => h ⟨j,hj,hs⟩
  obtain ⟨q,hq,hne,hd,ho⟩ := failed_interval_covered hp hr hr1 he hkn hfail k hk
  exact hfree q hq hne ho hd

/-- A large prime cannot pay for two positions in a short interval. -/
theorem quotient_large_unique {m K q i j : Nat}
    (hK : K < q) (hm : K ≤ m) (hi : i ≤ K) (hj : j ≤ K)
    (hdi : q ∣ m-i) (hdj : q ∣ m-j) : i=j := by
  by_cases h : i<j
  · have hd := Nat.dvd_sub hdi hdj
    rw [show m-i-(m-j)=j-i by omega] at hd
    have hq := Nat.le_of_dvd (by omega : 0<j-i) hd
    omega
  · by_cases h' : j<i
    · have hd := Nat.dvd_sub hdj hdi
      rw [show m-j-(m-i)=i-j by omega] at hd
      have hq := Nat.le_of_dvd (by omega : 0<i-j) hd
      omega
    · omega

/-- If no prime at most K can pay for a failed visit interval of
length K+1, then its certificate needs K+1 distinct blocker primes. -/
theorem distinct_blocker_budget {n r p m K : Nat}
    (hp : PrimeNat p) (hr : r<p) (hr1 : 1<r)
    (he : n=r+p*m) (hkn : visit r p K<n)
    (hsmall : ∀ q, PrimeNat q → q ≠ p → q≤K →
      ¬ OwnSupport n (visit r p K) q)
    (hfail : ∀ j ≤ K, visit r p j ∉ scan true n (visit r p j)) :
    ∃ f : Fin (K+1) → Nat,
      (∀ i, PrimeNat (f i) ∧ f i ≠ p ∧ K < f i ∧
        f i ∣ m-i.val ∧ OwnSupport n (visit r p K) (f i)) ∧
      (∀ i j, f i = f j → i=j) := by
  classical
  have hp0 : 0<p := by have := hp.1; omega
  have hm : K≤m := by
    by_cases h : K ≤ m
    · exact h
    · have hge := Nat.mul_le_mul_left p (by omega : m≤K)
      unfold visit at hkn
      omega
  have hex : ∀ i : Fin (K+1), ∃ q,
      PrimeNat q ∧ q ≠ p ∧ K<q ∧ q ∣ m-i.val ∧
        OwnSupport n (visit r p K) q := by
    intro i
    have hi : i.val ≤ K := by have := i.isLt; omega
    obtain ⟨q,hq,hne,hd,ho⟩ := failed_interval_covered hp hr hr1 he hkn hfail i.val hi
    have hlarge : K<q := by
      by_cases hx : q≤K
      · exact False.elim (hsmall q hq hne hx ho)
      · omega
    exact ⟨q,hq,hne,hlarge,hd,ho⟩
  let f : Fin (K+1) → Nat := fun i => Classical.choose (hex i)
  have hs : ∀ i, PrimeNat (f i) ∧ f i ≠ p ∧ K < f i ∧
      f i ∣ m-i.val ∧ OwnSupport n (visit r p K) (f i) :=
    fun i => Classical.choose_spec (hex i)
  refine ⟨f,hs,?_⟩
  intro i j hij
  apply Fin.ext
  have hdi := (hs i).2.2.2.1
  have hdj := (hs j).2.2.2.1
  rw [←hij] at hdj
  exact quotient_large_unique (hs i).2.2.1 hm
    (by have := i.isLt; omega) (by have := j.isLt; omega) hdi hdj

/-- Untimed coverage cannot be used as a converse to quotient_escape.
The q=5 owner is the very candidate that succeeds at offset 2. -/
theorem timing_control :
    2 ∈ scan true 17 2 ∧ OwnSupport 17 5 5 ∧
    OwnSupport 17 5 2 ∧ 5 ∣ (5:Nat) ∧ 2 ∣ (4:Nat) := by
  exact ⟨by decide, ⟨2,by decide,by decide,by decide⟩,
    ⟨1,by decide,by decide,by decide⟩,by decide,by decide⟩

#print axioms visit_diff
#print axioms earlier_visit
#print axioms distinct_prime_coprime
#print axioms failed_visit_quotient
#print axioms failed_prefix_iff
#print axioms failed_interval_covered
#print axioms quotient_escape
#print axioms quotient_large_unique
#print axioms distinct_blocker_budget
#print axioms timing_control

end ErdosGen.Depth460
