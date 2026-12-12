import PrimeCover

namespace PrimeCausalCRT

open PrimeCapacity ChronologicalCover CausalCut

/-- Adding a multiple of a prime preserves the prime-divisibility
of every translated endpoint, provided the candidate is below n. -/
theorem divisor_under_endpoint_shift
    (n M a p : Nat)
    (ha : a ≤ n) (hpM : p ∣ M) :
    p ∣ n-a ↔ p ∣ (n+M)-a := by
  have hshift : (n+M)-a = (n-a)+M := by omega
  rw [hshift]
  constructor
  · intro h
    exact Nat.dvd_add h hpM
  · intro h
    have hd : p ∣ ((n-a)+M)-M := Nat.dvd_sub h hpM
    have hc : ((n-a)+M)-M = n-a := by omega
    simpa only [hc] using hd

/-- A common nontrivial factor of two translates has an ATOMIC
subfactor at most their offset separation. This is valid at any
endpoint and converts the CRT restriction to the small modulus. -/
theorem atomic_collision_witness
    (n b c : Nat) (hcb : c < b) (hbn : b < n)
    (hn : ¬ Nat.Coprime (n-b) (n-c)) :
    ∃ p : Nat, Atomic p ∧ p ∣ n-b ∧ p ∣ n-c ∧ p ≤ b-c := by
  let g := Nat.gcd (n-b) (n-c)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg : 2 ≤ g := by
    have hne : g ≠ 1 := hn
    omega
  obtain ⟨p,hprime,hpg,_⟩ := atomic_factor_exists g hg
  have hpb : p ∣ n-b := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpc : p ∣ n-c := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hgap : p ∣ b-c := blocking_prime_divides_gap n c b p hcb hbn hpc hpb
  exact ⟨p,hprime,hpb,hpc,Nat.le_of_dvd (by omega) hgap⟩

private theorem coprime_of_no_common_atomic (x y : Nat) (hx : 0 < x)
    (h : ∀ p : Nat, Atomic p → p ∣ x → ¬ p ∣ y) :
    Nat.Coprime x y := by
  apply Classical.byContradiction
  intro hn
  let g := Nat.gcd x y
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hg : 2 ≤ g := by
    have hne : g ≠ 1 := hn
    omega
  obtain ⟨p,hprime,hpg,_⟩ := atomic_factor_exists g hg
  exact h p hprime (Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _))
    (Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _))

/-- The ENTIRE pairwise-coprimality decision is periodic under
adding a multiple of the primorial P(D), for offsets c<b≤D<n.
No artificial prime blockers or selection-order modifications. -/
theorem coprime_decision_under_primorial_shift
    (n D M b c : Nat)
    (hD : D < n) (hcb : c < b) (hbD : b ≤ D)
    (hm : CausalCut.primorial D ∣ M) :
    Nat.Coprime (n-b) (n-c) ↔
      Nat.Coprime ((n+M)-b) ((n+M)-c) := by
  have hbn : b < n := by omega
  have hcn : c < n := by omega
  have hshift : b < n+M := by omega
  constructor
  · intro h
    apply Classical.byContradiction
    intro hbad
    obtain ⟨p,hp,hpbb,hpcc,hgap⟩ :=
      atomic_collision_witness (n+M) b c hcb hshift hbad
    have hpD : p ≤ D := by omega
    have hpM : p ∣ M :=
      Nat.dvd_trans (atomic_divides_primorial D p hp hpD) hm
    have hpb : p ∣ n-b :=
      (divisor_under_endpoint_shift n M b p (by omega) hpM).mpr hpbb
    have hpc : p ∣ n-c :=
      (divisor_under_endpoint_shift n M c p (by omega) hpM).mpr hpcc
    have hd : p ∣ Nat.gcd (n-b) (n-c) := Nat.dvd_gcd hpb hpc
    rw [h] at hd
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
    have hp2 := hp.1
    omega
  · intro h
    apply Classical.byContradiction
    intro hbad
    obtain ⟨p,hp,hpbb,hpcc,hgap⟩ :=
      atomic_collision_witness n b c hcb hbn hbad
    have hpD : p ≤ D := by omega
    have hpM : p ∣ M :=
      Nat.dvd_trans (atomic_divides_primorial D p hp hpD) hm
    have hpb : p ∣ (n+M)-b :=
      (divisor_under_endpoint_shift n M b p (by omega) hpM).mp hpbb
    have hpc : p ∣ (n+M)-c :=
      (divisor_under_endpoint_shift n M c p (by omega) hpM).mp hpcc
    have hd : p ∣ Nat.gcd ((n+M)-b) ((n+M)-c) :=
      Nat.dvd_gcd hpb hpc
    rw [h] at hd
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
    have hp2 := hp.1
    omega

/-- Every previously selected offset is tested against the same
coprimality decision at n and n+M; the full Boolean fold agrees. -/
theorem prior_owners_decide_same
    (n D M b : Nat) (used : List Nat)
    (hD : D < n) (hbD : b ≤ D)
    (hbefore : ∀ c ∈ used, c < b)
    (hm : CausalCut.primorial D ∣ M) :
    used.all (fun c => decide (Nat.Coprime (n-b) (n-c))) =
      used.all (fun c => decide
        (Nat.Coprime ((n+M)-b) ((n+M)-c))) := by
  induction used with
  | nil => rfl
  | cons c cs ih =>
    have hc : c < b := hbefore c (by simp)
    have hiff := coprime_decision_under_primorial_shift
      n D M b c hD hc hbD hm
    have htail : ∀ d ∈ cs, d < b :=
      fun d hd => hbefore d (by simp [hd])
    have hrec := ih htail
    have hdec : decide (Nat.Coprime (n-b) (n-c)) =
        decide (Nat.Coprime ((n+M)-b) ((n+M)-c)) :=
      (decide_eq_decide).mpr hiff
    simp only [List.all_cons, hdec, hrec]

/-- Novel formal bridge: the *entire greedy scan history*, not only
pairwise feasibility or a synthetic assignment of blocking primes,
is invariant under positive shifts by a multiple of P(D).
This holds for arbitrary strictly increasing bounded candidate lists
and previously selected offsets before the first candidate. -/
theorem scan_periodic_under_primorial_shift
    (n D M : Nat) (used todo : List Nat)
    (hD : D < n) (hm : CausalCut.primorial D ∣ M)
    (horder : todo.Pairwise (· < ·))
    (hbound : ∀ b ∈ todo, b ≤ D)
    (hbefore : ∀ c ∈ used, ∀ b ∈ todo, c < b) :
    CausalCut.scan n used todo =
      CausalCut.scan (n+M) used todo := by
  induction todo generalizing used with
  | nil => rfl
  | cons b tail ih =>
    have hp := List.pairwise_cons.mp horder
    have hbD := hbound b (by simp)
    have hall := prior_owners_decide_same n D M b used
      hD hbD (fun c hc => hbefore c hc b (by simp)) hm
    simp only [CausalCut.scan]
    rw [hall]
    split
    · apply ih (b :: used) hp.2
      · intro d hd
        exact hbound d (by simp [hd])
      · intro c hc d hd
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact hp.1 d hd
        · exact hbefore c hc d (by simp [hd])
    · exact ih used hp.2
        (fun d hd => hbound d (by simp [hd]))
        (fun c hc d hd => hbefore c hc d (by simp [hd]))

/-- The concrete consecutive prefix 1..D of the exact anchored greedy
scan is periodic in n modulo P(D), provided n>D.
No unbounded-tail weight is inferred. -/
theorem anchored_prefix_replay
    (n D M : Nat) (hD : D < n)
    (hm : CausalCut.primorial D ∣ M) :
    CausalCut.scan n [0] (List.range (D+1) |>.drop 1) =
      CausalCut.scan (n+M) [0] (List.range (D+1) |>.drop 1) := by
  apply scan_periodic_under_primorial_shift n D M [0] _
    hD hm (List.pairwise_lt_range).drop
  · intro b hb
    have hbrange := List.mem_range.mp (List.mem_of_mem_drop hb)
    omega
  · intro c hc b hb
    have hc0 : c = 0 := by simpa using hc
    subst c
    cases D with
    | zero => simp at hb
    | succ D =>
      rw [List.range_succ_eq_map] at hb
      simp at hb
      omega

/-- Core executable positive sample of the CRT history replay.
D=10, n=13 and m=13+P(10)=223 are not equal, yet their entire
anchored prefix decision histories through D coincide. -/
theorem replay_n13_mod_P10 :
    CausalCut.scan 13 [0] (List.range 11 |>.drop 1) =
      CausalCut.scan 223 [0] (List.range 11 |>.drop 1) := by
  decide

#print axioms prior_owners_decide_same
#print axioms scan_periodic_under_primorial_shift
#print axioms anchored_prefix_replay
#print axioms replay_n13_mod_P10

#print axioms divisor_under_endpoint_shift
#print axioms atomic_collision_witness
#print axioms coprime_decision_under_primorial_shift

end PrimeCausalCRT
