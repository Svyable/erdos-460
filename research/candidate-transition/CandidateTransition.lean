import Delay

namespace MiddleDelay.CandidateTransition

def hit (n p j : Nat) : Nat := n % p + j*p

def quotient (n p j : Nat) : Nat := n/p-j

def Eligible (n p j : Nat) : Prop := Nat.Coprime (quotient n p j) n

theorem hit_identity {n p j : Nat} (hj : j < n/p) :
    n-hit n p j = p*quotient n p j := by
  unfold hit quotient
  rw [Nat.mul_sub, Nat.mul_comm p j]
  have h := Nat.mod_add_div n p
  have hh := Nat.mul_le_mul_left p (Nat.le_of_lt hj)
  rw [Nat.mul_comm p j] at hh
  omega

theorem hit_strict {n p j : Nat} (hp : 0 < p)
    (hres : 0 < n%p) (hj : j < n/p) :
    0 < hit n p j ∧ hit n p j < n := by
  have h := Nat.mod_add_div n p
  have hh := Nat.mul_lt_mul_of_pos_left hj hp
  unfold hit
  rw [Nat.mul_comm p j] at hh
  omega

theorem prime_coprime_anchor {n p : Nat} (hp : Prime p) (hn : ¬ p ∣ n) :
    Nat.Coprime p n := by
  by_cases hc : Nat.Coprime p n
  · exact hc
  · obtain ⟨r,hr,hrp,hrn⟩ := common_prime (by have := hp.1; omega) hc
    have he : r = p := (hp.2 r hrp).resolve_left (by have := hr.1; omega)
    exact False.elim (hn (he ▸ hrn))

/-- The two eligibility tests are equivalent for every valid prime hit.
    A cofactor passing this test need not be accepted by the greedy scan. -/
theorem eligible_iff {n p j : Nat} (hp : Prime p) (hn : ¬ p ∣ n)
    (hj : j < n/p) :
    Eligible n p j ↔ Nat.Coprime (n-hit n p j) n := by
  unfold Eligible
  rw [hit_identity hj]
  constructor
  · exact (prime_coprime_anchor hp hn).mul_left
  · intro hc
    by_cases h : Nat.Coprime (quotient n p j) n
    · exact h
    · obtain ⟨q,hq,hqd,hqn⟩ := common_prime (by unfold quotient; omega) h
      have hd : q ∣ p*quotient n p j :=
        Nat.dvd_trans hqd (Nat.dvd_mul_left _ _)
      exact False.elim (not_coprime hq hd hqn hc)

/-- At any eligible candidate, either its designated prime already has
    a selected owner by this deadline, or an actual earlier selected
    owner of a DIFFERENT prime dividing the cofactor blocks it. -/
theorem candidate_dichotomy {n Y p j : Nat} {B : Nat → Prop}
    (hS : Scan n B) (hA : Anchored n Y)
    (hp : Prime p) (hn : ¬ p ∣ n) (hj : j < n/p)
    (he : Eligible n p j) :
    (∃ a, B a ∧ a ≤ hit n p j ∧ p ∣ n-a) ∨
      ∃ q c, Prime q ∧ Y < q ∧ q ≠ p ∧ B c ∧ c < hit n p j ∧
        q ∣ quotient n p j ∧ q ∣ n-c := by
  classical
  have hp0 : 0 < p := by have := hp.1; omega
  have hr : 0 < n%p := by
    by_cases hz : n%p = 0
    · exact False.elim (hn (Nat.dvd_of_mod_eq_zero hz))
    · omega
  obtain ⟨hpos,hlt⟩ := hit_strict hp0 hr hj
  have hel := (eligible_iff hp hn hj).mp he
  have hpd : p ∣ n-hit n p j := by
    rw [hit_identity hj]
    exact Nat.dvd_mul_right _ _
  by_cases hb : B (hit n p j)
  · exact Or.inl ⟨_,hb,Nat.le_refl _,hpd⟩
  · have hex : ∃ c, B c ∧ c < hit n p j ∧
        ¬ Nat.Coprime (n-hit n p j) (n-c) := by
      by_cases h : ∃ c, B c ∧ c < hit n p j ∧
          ¬ Nat.Coprime (n-hit n p j) (n-c)
      · exact h
      · exfalso
        refine hb ((hS.2 _ hpos hlt).mpr ⟨hel,?_⟩)
        intro c hc hca
        by_cases hco : Nat.Coprime (n-hit n p j) (n-c)
        · exact hco
        · exact False.elim (h ⟨c,hc,hca,hco⟩)
    obtain ⟨c,hc,hca,hco⟩ := hex
    obtain ⟨q,hq,hqd,hqc⟩ := common_prime (by omega) hco
    by_cases hqp : q = p
    · exact Or.inl ⟨c,hc,by omega,hqp ▸ hqc⟩
    · have hqY := factor_large hA hel hq hqd
      rw [hit_identity hj] at hqd
      have hqc' := (distinct_prime_coprime hp hq hqp).dvd_of_dvd_mul_left hqd
      exact Or.inr ⟨q,c,hq,hqY,hqp,hc,hca,hqc',hqc⟩

/-- In a short quotient-index window, the same cofactor blocker cannot
    explain two different candidates. This is independent of how many
    primes share a selected owner. -/
theorem quotient_blockers_distinct {n p Y : Nat} {J : List Nat}
    {f : Nat → Nat} (hnd : J.Nodup)
    (hJ : ∀ j ∈ J, j < n/p)
    (hspan : ∀ i ∈ J, ∀ j ∈ J, i < j → j-i ≤ Y)
    (hf : ∀ j ∈ J, Y < f j ∧ f j ∣ quotient n p j) :
    (J.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hnd)
  intro i j hi hj hne he
  have hi' := hf i hi
  have hj' := hf j hj
  have hib := hJ i hi
  have hjb := hJ j hj
  have hdj : f i ∣ quotient n p j := he ▸ hj'.2
  by_cases hlt : i < j
  · have hd := Nat.dvd_sub hi'.2 hdj
    have hdiff : quotient n p i - quotient n p j = j-i := by
      unfold quotient
      omega
    rw [hdiff] at hd
    have hle := Nat.le_of_dvd (by omega : 0 < j-i) hd
    have hsp := hspan i hi j hj hlt
    omega
  · have hlt' : j < i := by omega
    have hd := Nat.dvd_sub hdj hi'.2
    have hdiff : quotient n p j - quotient n p i = i-j := by
      unfold quotient
      omega
    rw [hdiff] at hd
    have hle := Nat.le_of_dvd (by omega : 0 < i-j) hd
    have hsp := hspan j hj i hi hlt'
    omega

/-- The candidate window is a genuine earlier-prime demand if its
    designated prime has not been acquired by the end of the window.
    R is any containing pool of previously acquired nonanchor primes. -/
theorem unacquired_window_budget {n Y p H : Nat} {B : Nat → Prop}
    (hS : Scan n B) (hA : Anchored n Y)
    (hp : Prime p) (hn : ¬ p ∣ n)
    (J R : List Nat) (hnd : J.Nodup)
    (hJ : ∀ j ∈ J, j < n/p ∧ hit n p j ≤ H ∧ Eligible n p j)
    (hspan : ∀ i ∈ J, ∀ j ∈ J, i < j → j-i ≤ Y)
    (hno : ¬ ∃ a, B a ∧ a ≤ H ∧ p ∣ n-a)
    (hR : ∀ q c, Prime q → Y < q → q ≠ p → B c → c < H →
       q ∣ n-c → q ∈ R) :
    J.length ≤ R.length := by
  classical
  have hex : ∀ j ∈ J, ∃ q, q ∈ R ∧ Y < q ∧ q ∣ quotient n p j := by
    intro j hj
    obtain ⟨hj',hH,he⟩ := hJ j hj
    rcases candidate_dichotomy hS hA hp hn hj' he with h | h
    · obtain ⟨a,ha,hle,hpa⟩ := h
      exact False.elim (hno ⟨a,ha,Nat.le_trans hle hH,hpa⟩)
    · obtain ⟨q,c,hq,hqY,hqp,hc,hca,hqd,hqc⟩ := h
      exact ⟨q,hR q c hq hqY hqp hc (by omega) hqc,hqY,hqd⟩
  let f (j : Nat) : Nat := if hj : j ∈ J then Classical.choose (hex j hj) else 0
  have hf : ∀ j ∈ J, f j ∈ R ∧ Y < f j ∧ f j ∣ quotient n p j := by
    intro j hj
    simpa only [f,dite_eq_left hj] using Classical.choose_spec (hex j hj)
  have hd := quotient_blockers_distinct hnd (fun j hj => (hJ j hj).1)
    hspan (fun j hj => (hf j hj).2)
  have hsub : J.map f ⊆ R := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact (hf j hj).1
  simpa only [List.length_map] using hd.length_le_of_subset hsub

/-- Finite controls: anchor-eligible first hits can be rejected, so the
    quotient-window theorem cannot be promoted to an acquisition theorem.
    At P(19), n%79=70 (anchor-ineligible);
    its next hit 149 is eligible but rejected by owner 31 of 59. -/
theorem eligible_not_accepted_fixture {B : Nat → Prop}
    (hS : Scan 9699690 B) :
    Eligible 9699690 79 1 ∧ hit 9699690 79 1 = 149 ∧ ¬ B 149 := by
  have hcheck : ∀ a : Fin 31, 0 < a.val →
      Nat.Coprime (9699690-a.val) 9699690 →
      Nat.Coprime (9699690-31) (9699690-a.val) := by decide
  have h31 : B 31 := by
    apply (hS.2 31 (by decide) (by decide)).mpr
    refine ⟨by decide,?_⟩
    intro a ha hlt
    have ha0 := (hS.1 a ha).1
    have hel := ((hS.2 a ha0 (hS.1 a ha).2).mp ha).1
    exact hcheck ⟨a,hlt⟩ ha0 hel
  refine ⟨by unfold Eligible quotient; decide,by decide,?_⟩
  intro h149
  have h := selected_coprime hS h31 h149 (by decide)
  exact (by decide : ¬ Nat.Coprime (9699690-149) (9699690-31)) h

#print axioms hit_identity
#print axioms eligible_iff
#print axioms candidate_dichotomy
#print axioms quotient_blockers_distinct
#print axioms unacquired_window_budget
#print axioms eligible_not_accepted_fixture

end MiddleDelay.CandidateTransition
