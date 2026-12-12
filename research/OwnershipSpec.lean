import Init
namespace Erdos460Spec
/-- Anchored offset schedule, with rejection witnessed by an earlier prime owner. -/
def Schedule (n : Nat) (S : Nat → Prop) : Prop :=
  S 0 ∧ (∀ a, S a → a < n) ∧
  (∀ a b p, S a → S b → p > 1 → p ∣ n-a → p ∣ n-b → a = b) ∧
  (∀ d, 0 < d → d < n → ¬ S d → ∃ a p, S a ∧ a < d ∧ p > 1 ∧ p ∣ n-a ∧ p ∣ n-d)

theorem unique_schedule {n : Nat} {S T : Nat → Prop}
    (hs : Schedule n S) (ht : Schedule n T) : ∀ d, S d ↔ T d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    constructor
    · intro hd
      apply Classical.byContradiction
      intro hn
      have hpos : 0 < d := by
        by_cases h : d = 0
        · exact False.elim (hn (h ▸ ht.1))
        · omega
      obtain ⟨a,p,ha,had,hp,hpa,hpd⟩ := ht.2.2.2 d hpos (hs.2.1 d hd) hn
      have he := hs.2.2.1 a d p ((ih a had).mpr ha) hd hp hpa hpd
      omega
    · intro hd
      apply Classical.byContradiction
      intro hn
      have hpos : 0 < d := by
        by_cases h : d = 0
        · exact False.elim (hn (h ▸ hs.1))
        · omega
      obtain ⟨a,p,ha,had,hp,hpa,hpd⟩ := hs.2.2.2 d hpos (ht.2.1 d hd) hn
      have he := ht.2.2.1 a d p ((ih a had).mp ha) hd hp hpa hpd
      omega
/-- The owner is the unique selected offset whose translate contains p. -/
def Owns (n : Nat) (S : Nat → Prop) (p a : Nat) : Prop := S a ∧ p ∣ n-a

theorem owner_unique {n p a b : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hp : 1 < p) (ha : Owns n S p a) (hb : Owns n S p b) : a = b :=
  hs.2.2.1 a b p ha.1 hb.1 hp ha.2 hb.2

/-- Exact local transition: selection iff no earlier divisor collision. -/
theorem transition {n d : Nat} {S : Nat → Prop} (hs : Schedule n S)
    (hd : 0 < d) (hn : d < n) : S d ↔
      ¬ ∃ a p, Owns n S p a ∧ a < d ∧ 1 < p ∧ p ∣ n-d := by
  constructor
  · intro h ⟨a,p,ha,had,hp,hpd⟩
    have he := owner_unique hs hp ha ⟨h,hpd⟩
    omega
  · intro h
    apply Classical.byContradiction
    intro hnot
    obtain ⟨a,p,ha,had,hp,hpa,hpd⟩ := hs.2.2.2 d hd hn hnot
    exact h ⟨a,p,⟨ha,hpa⟩,had,hp,hpd⟩
/-- Well-founded greedy recursion, with the anchor at zero. -/
def Run (n d : Nat) : Prop :=
  d < n ∧ (d = 0 ∨ ¬ ∃ a, ∃ _h : a < d,
    Run n a ∧ ∃ p, 1 < p ∧ p ∣ n-a ∧ p ∣ n-d)
termination_by d

theorem run_schedule (n : Nat) (hn : 0 < n) : Schedule n (Run n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Run]; exact ⟨hn, Or.inl rfl⟩
  · intro a ha
    rw [Run] at ha
    exact ha.1
  · intro a b p ha hb hp hpa hpb
    rcases Nat.lt_trichotomy a b with hab | hab | hab
    · have hb' := hb
      rw [Run] at hb'
      rcases hb'.2 with hz | hno
      · omega
      · exact False.elim (hno ⟨a,hab,ha,p,hp,hpa,hpb⟩)
    · exact hab
    · have ha' := ha
      rw [Run] at ha'
      rcases ha'.2 with hz | hno
      · omega
      · exact False.elim (hno ⟨b,hab,hb,p,hp,hpb,hpa⟩)
  · intro d hd hdn hnot
    apply Classical.byContradiction
    intro hnone
    apply hnot
    rw [Run]
    refine ⟨hdn, Or.inr ?_⟩
    intro ⟨a,had,ha,p,hp,hpa,hpd⟩
    exact hnone ⟨a,p,ha,had,hp,hpa,hpd⟩

/-- Prime property in divisor form, independent of Mathlib imports. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ q, 1 < q → q ∣ p → q = p

/-- Every prime at most the anchor has an owner by its own translate. -/
theorem prime_acquired {n p : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hp : Prime p) (hpn : p ≤ n) :
    ∃ a, Owns n S p a ∧ a ≤ n-p := by
  have he : n-(n-p) = p := Nat.sub_sub_self hpn
  by_cases h : S (n-p)
  · exact ⟨n-p, ⟨h, by rw [he]; exact Nat.dvd_refl p⟩, Nat.le_refl _⟩
  · have hpos : 0 < n-p := by
      by_cases hz : n-p = 0
      · exact False.elim (h (hz ▸ hs.1))
      · omega
    obtain ⟨a,q,ha,had,hq,hqa,hqd⟩ := hs.2.2.2 (n-p) hpos (by have := hp.1; omega) h
    rw [he] at hqd
    have hqp := hp.2 q hq hqd
    subst q
    exact ⟨a,⟨ha,hqa⟩,Nat.le_of_lt had⟩

/-- Canonical run is the only schedule. -/
theorem canonical {n : Nat} {S : Nat → Prop} (hs : Schedule n S) :
    ∀ d, S d ↔ Run n d :=
  unique_schedule hs (run_schedule n (hs.2.1 0 hs.1))
/-- Original anchored greedy rule in positive offset coordinates. -/
def GreedyOffsets (n : Nat) (G : Nat → Prop) : Prop :=
  (∀ a, G a → 0 < a ∧ a < n ∧ Nat.Coprime (n-a) n) ∧
  (∀ a b, G a → G b → a ≠ b → Nat.Coprime (n-a) (n-b)) ∧
  (∀ d, 0 < d → d < n → Nat.Coprime (n-d) n →
    (∀ a, G a → a < d → Nat.Coprime (n-d) (n-a)) → G d)

theorem coprime_iff_no_divisor (x y : Nat) (hx : 0 < x) (_hy : 0 < y) :
    Nat.Coprime x y ↔ ¬ ∃ p, 1 < p ∧ p ∣ x ∧ p ∣ y := by
  constructor
  · intro h ⟨p,hp,hpx,hpy⟩
    have hg := Nat.dvd_gcd hpx hpy
    change x.gcd y = 1 at h
    rw [h] at hg
    have := Nat.le_of_dvd (by decide : 0 < 1) hg
    omega
  · intro h
    change x.gcd y = 1
    have hg : 0 < x.gcd y := by
      have hd := Nat.gcd_dvd_left x y
      by_cases hz : x.gcd y = 0
      · rw [hz] at hd
        simp at hd
        omega
      · omega
    by_cases he : x.gcd y = 1
    · exact he
    · exact False.elim (h ⟨x.gcd y, by omega, Nat.gcd_dvd_left x y, Nat.gcd_dvd_right x y⟩)

theorem schedule_greedy {n : Nat} {S : Nat → Prop} (hs : Schedule n S) :
    GreedyOffsets n (fun a => 0 < a ∧ S a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ⟨ha, hS⟩
    have han := hs.2.1 a hS
    have hn := hs.2.1 0 hs.1
    refine ⟨ha,han,(coprime_iff_no_divisor (n-a) n (by omega) (by omega)).mpr ?_⟩
    intro ⟨p,hp,hpa,hpn⟩
    have he := hs.2.2.1 a 0 p hS hs.1 hp hpa (by simpa using hpn)
    omega
  · intro a b ha hb hab
    have han := hs.2.1 a ha.2
    have hbn := hs.2.1 b hb.2
    apply (coprime_iff_no_divisor (n-a) (n-b) (by omega) (by omega)).mpr
    intro ⟨p,hp,hpa,hpb⟩
    exact hab (hs.2.2.1 a b p ha.2 hb.2 hp hpa hpb)
  · intro d hd hdn hc hprev
    refine ⟨hd,(transition hs hd hdn).mpr ?_⟩
    intro ⟨a,p,ha,had,hp,hpd⟩
    by_cases hz : a = 0
    · subst a
      exact (coprime_iff_no_divisor (n-d) n (by omega) (by omega)).mp hc ⟨p,hp,hpd,by simpa using ha.2⟩
    · have han := hs.2.1 a ha.1
      exact (coprime_iff_no_divisor (n-d) (n-a) (by omega) (by omega)).mp
        (hprev a ⟨by omega,ha.1⟩ had) ⟨p,hp,hpd,ha.2⟩

theorem greedy_schedule {n : Nat} {G : Nat → Prop} (hn : 0 < n)
    (hg : GreedyOffsets n G) : Schedule n (fun a => a = 0 ∨ G a) := by
  refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
  · intro a ha
    rcases ha with rfl | ha
    · exact hn
    · exact (hg.1 a ha).2.1
  · intro a b p ha hb hp hpa hpb
    by_cases he : a = b
    · exact he
    · exfalso
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact he rfl
      · have h := hg.1 b hb
        exact (coprime_iff_no_divisor (n-b) n (by omega) hn).mp h.2.2
          ⟨p,hp,hpb,by simpa using hpa⟩
      · have h := hg.1 a ha
        exact (coprime_iff_no_divisor (n-a) n (by omega) hn).mp h.2.2
          ⟨p,hp,hpa,by simpa using hpb⟩
      · have h1 := hg.1 a ha
        have h2 := hg.1 b hb
        exact (coprime_iff_no_divisor (n-a) (n-b) (by omega) (by omega)).mp
          (hg.2.1 a b ha hb he) ⟨p,hp,hpa,hpb⟩
  · intro d hd hdn hnot
    apply Classical.byContradiction
    intro hnone
    apply hnot
    right
    apply hg.2.2 d hd hdn
    · apply (coprime_iff_no_divisor (n-d) n (by omega) hn).mpr
      intro ⟨p,hp,hpd,hpn⟩
      exact hnone ⟨0,p,Or.inl rfl,hd,hp,by simpa using hpn,hpd⟩
    · intro a ha had
      have h := hg.1 a ha
      apply (coprime_iff_no_divisor (n-d) (n-a) (by omega) (by omega)).mpr
      intro ⟨p,hp,hpd,hpa⟩
      exact hnone ⟨a,p,Or.inr ha,had,hp,hpa,hpd⟩
/-- Exact reciprocal cost over positive offsets, with rational arithmetic. -/
noncomputable def Cost (n : Nat) (G : Nat → Prop) : Rat :=
  ((List.range n).map fun a => @ite Rat (0 < a ∧ G a) (Classical.propDecidable _) ((1 : Rat) / (a : Rat)) 0).sum

theorem cost_congr {n : Nat} {G T : Nat → Prop} (h : ∀ a, 0 < a → (G a ↔ T a)) :
    Cost n G = Cost n T := by
  unfold Cost
  congr 1
  apply List.map_congr_left
  intro a _
  by_cases ha : 0 < a
  · by_cases hg : G a
    · have ht := (h a ha).mp hg
      simp [ha,hg,ht]
    · have ht : ¬ T a := fun ht => hg ((h a ha).mpr ht)
      simp [ha,hg,ht]
  · simp [ha]

theorem greedy_cost_exact {n : Nat} {G : Nat → Prop} (hn : 0 < n) (hg : GreedyOffsets n G) :
    Cost n G = Cost n (Run n) := by
  apply cost_congr
  intro a ha
  have h := canonical (greedy_schedule hn hg) a
  simpa [Nat.ne_of_gt ha] using h
/-- Acquired divisors at a strict prefix boundary. -/
def Acquired (n : Nat) (S : Nat → Prop) (t p : Nat) : Prop :=
  1 < p ∧ ∃ a, a < t ∧ Owns n S p a

theorem acquired_mono {n t u p : Nat} {S : Nat → Prop} (htu : t ≤ u)
    (h : Acquired n S t p) : Acquired n S u p := by
  obtain ⟨hp,a,hat,ha⟩ := h
  exact ⟨hp,a,by omega,ha⟩

/-- Exact state update: no acquired divisor is lost, and only a selected
    translate can add divisors. -/
theorem acquired_step {n t p : Nat} {S : Nat → Prop} :
    Acquired n S (t+1) p ↔ Acquired n S t p ∨ (1 < p ∧ Owns n S p t) := by
  constructor
  · rintro ⟨hp,a,ha,ho⟩
    by_cases he : a = t
    · subst a; exact Or.inr ⟨hp,ho⟩
    · exact Or.inl ⟨hp,a,by omega,ho⟩
  · rintro (h | ⟨hp,ho⟩)
    · exact acquired_mono (by omega) h
    · exact ⟨hp,t,by omega,ho⟩

/-- No overlap between old and newly acquired divisors. -/
theorem acquisition_disjoint {n t p : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (h : Acquired n S t p) : ¬ Owns n S p t := by
  intro ht
  obtain ⟨hp,a,ha,ho⟩ := h
  have he := owner_unique hs hp ho ht
  omega

/-- Rejection is exactly a hit on the prefix acquisition state. -/
theorem rejected_iff_hit {n t : Nat} {S : Nat → Prop} (hs : Schedule n S)
    (ht : 0 < t) (hn : t < n) :
    ¬ S t ↔ ∃ p, Acquired n S t p ∧ p ∣ n-t := by
  constructor
  · intro h
    obtain ⟨a,p,ha,hat,hp,hpa,hpt⟩ := hs.2.2.2 t ht hn h
    exact ⟨p,⟨hp,a,hat,ha,hpa⟩,hpt⟩
  · rintro ⟨p,hp,hpt⟩ h
    exact acquisition_disjoint hs hp ⟨h,hpt⟩

/-- Every prime whose own translate has been scanned is already acquired. -/
theorem deadline_prefix {n t p : Nat} {S : Nat → Prop} (hs : Schedule n S)
    (hp : Prime p) (hpn : p ≤ n) (ht : n-p < t) : Acquired n S t p := by
  obtain ⟨a,ha,had⟩ := prime_acquired hs hp hpn
  exact ⟨hp.1,a,by omega,ha⟩
/-- Causal collisions are precisely positive multiples of an owned divisor. -/
theorem collision_gap {n a d p : Nat} (had : a ≤ d) (hdn : d ≤ n)
    (ha : p ∣ n-a) : p ∣ n-d ↔ p ∣ d-a := by
  constructor
  · intro hd
    have h := Nat.dvd_sub ha hd
    have he : (n-a)-(n-d) = d-a := by omega
    rwa [he] at h
  · intro hg
    have h := Nat.dvd_sub ha hg
    have he : (n-a)-(d-a) = n-d := by omega
    rwa [he] at h

/-- A rejection cannot be caused by a divisor larger than the elapsed time. -/
theorem rejection_gap_bound {n d : Nat} {S : Nat → Prop} (hs : Schedule n S)
    (hd : 0 < d) (hdn : d < n) (hr : ¬ S d) :
    ∃ a p, Owns n S p a ∧ a < d ∧ 1 < p ∧ p ∣ d-a ∧ p ≤ d-a := by
  obtain ⟨a,p,ha,had,hp,hpa,hpd⟩ := hs.2.2.2 d hd hdn hr
  have hg := (collision_gap (Nat.le_of_lt had) (Nat.le_of_lt hdn) hpa).mp hpd
  exact ⟨a,p,⟨ha,hpa⟩,had,hp,hg,Nat.le_of_dvd (by omega) hg⟩

/-- Exact causal covering in offset coordinates. -/
theorem rejection_iff_progression {n d : Nat} {S : Nat → Prop} (hs : Schedule n S)
    (hd : 0 < d) (hdn : d < n) : ¬ S d ↔
    ∃ a p, Owns n S p a ∧ a < d ∧ 1 < p ∧ p ∣ d-a := by
  constructor
  · intro h
    obtain ⟨a,p,ha,had,hp,hg,_⟩ := rejection_gap_bound hs hd hdn h
    exact ⟨a,p,ha,had,hp,hg⟩
  · rintro ⟨a,p,ha,had,hp,hg⟩ h
    have hpd := (collision_gap (Nat.le_of_lt had) (Nat.le_of_lt hdn) ha.2).mpr hg
    have he := owner_unique hs hp ha ⟨h,hpd⟩
    omega
/-- Unanchored greedy rule, with the first positive offset selected. -/
def Unanchored (m : Nat) (G : Nat → Prop) : Prop :=
  (∀ a, G a → 0 < a ∧ a < m) ∧
  (∀ a b, G a → G b → a ≠ b → Nat.Coprime (m-a) (m-b)) ∧
  (∀ d, 0 < d → d < m → (∀ a, G a → a < d → Nat.Coprime (m-d) (m-a)) → G d)

/-- Shift conjugacy: the anchored schedule at n is the unanchored
    schedule at n+1, including its first offset. -/
theorem shift_unanchored {n : Nat} {S : Nat → Prop} (hs : Schedule n S) :
    Unanchored (n+1) (fun a => 0 < a ∧ S (a-1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have h := hs.2.1 (a-1) ha.2
    exact ⟨ha.1,by omega⟩
  · intro a b ha hb hab
    have h1 := hs.2.1 (a-1) ha.2
    have h2 := hs.2.1 (b-1) hb.2
    have ea : n+1-a = n-(a-1) := by omega
    have eb : n+1-b = n-(b-1) := by omega
    rw [ea,eb]
    apply (coprime_iff_no_divisor _ _ (by omega) (by omega)).mpr
    intro ⟨p,hp,hpa,hpb⟩
    have he := hs.2.2.1 (a-1) (b-1) p ha.2 hb.2 hp hpa hpb
    omega
  · intro d hd hdn hprev
    refine ⟨hd,?_⟩
    by_cases he : d = 1
    · simpa [he] using hs.1
    · apply (transition hs (by omega : 0 < d-1) (by omega : d-1 < n)).mpr
      intro ⟨a,p,ha,had,hp,hpd⟩
      have hc := hprev (a+1) ⟨by omega,by simpa using ha.1⟩ (by omega)
      have ea : n+1-(a+1) = n-a := by omega
      have ed : n+1-d = n-(d-1) := by omega
      rw [ea,ed] at hc
      exact (coprime_iff_no_divisor _ _ (by omega) (by omega)).mp hc ⟨p,hp,hpd,ha.2⟩

/-- The full pointwise divergence target, with no subsequence restriction. -/
def Diverges (W : Nat → Rat) : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n → (C : Rat) < W n

def FullTarget : Prop := Diverges (fun n => Cost n (Run n))

/-- A uniform lower bound on the canonical run proves the original
    positive-offset greedy divergence for every family of schedules. -/
theorem full_target_transfer (h : FullTarget) (G : Nat → Nat → Prop)
    (hg : ∀ n, 0 < n → GreedyOffsets n (G n)) :
    Diverges (fun n => Cost n (G n)) := by
  intro C
  obtain ⟨N,hN⟩ := h C
  refine ⟨N+1,?_⟩
  intro n hn
  change (C : Rat) < Cost n (G n)

  rw [greedy_cost_exact (by omega : 0 < n) (hg n (by omega))]
  exact hN n (by omega)
/-- Every integer greater than one has a prime divisor, using only the
    divisor characterization of primality and strong induction. -/
theorem prime_factor : ∀ t : Nat, 1 < t → ∃ p, Prime p ∧ p ∣ t := by
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hprime : Prime t
    · exact ⟨t,hprime,Nat.dvd_refl t⟩
    · have hfac : ∃ q, 1 < q ∧ q ∣ t ∧ q < t := by
        apply Classical.byContradiction
        intro hnone
        apply hprime
        refine ⟨ht,?_⟩
        intro q hq hqt
        by_cases he : q = t
        · exact he
        · have hle := Nat.le_of_dvd (by omega : 0 < t) hqt
          exact False.elim (hnone ⟨q,hq,hqt,by omega⟩)
      obtain ⟨q,hq,hqt,hqlt⟩ := hfac
      obtain ⟨p,hp,hpq⟩ := ih q hqlt hq
      exact ⟨p,hp,Nat.dvd_trans hpq hqt⟩

/-- If n contains every prime up to Y, a nontrivial integer coprime to n
    has size strictly greater than Y. -/
theorem rough_of_coprime {n Y t : Nat}
    (hn : ∀ p, Prime p → p ≤ Y → p ∣ n) (hc : Nat.Coprime t n)
    (ht : 1 < t) : Y < t := by
  obtain ⟨p,hp,hpt⟩ := prime_factor t ht
  have hle : p ≤ t := Nat.le_of_dvd (by omega) hpt
  by_cases hpy : p ≤ Y
  · have hpn := hn p hp hpy
    have hg := Nat.dvd_gcd hpt hpn
    change t.gcd n = 1 at hc
    rw [hc] at hg
    have : p ≤ 1 := Nat.le_of_dvd (by decide : 0 < 1) hg
    have hpgt := hp.1
    omega
  · omega

/-- Every selected positive translate is coprime to the anchor. -/
theorem selected_coprime {n a : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (ha : 0 < a) (hsa : S a) :
    Nat.Coprime (n-a) n :=
  (schedule_greedy hs).1 a ⟨ha,hsa⟩ |>.2.2

/-- Arithmetic dichotomy for near co-ownership by two coprime factors.
    The complementary quotient is either one or exceeds the full
    small-prime cutoff of the anchor. This is an actual-owner lemma:
    the prime-divisibility assumptions hold for the SAME integer n. -/
theorem near_pair_rough_dichotomy {n a p q K Y : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hsa : S a) (ha0 : 0 < a)
    (hn : ∀ r, Prime r → r ≤ Y → r ∣ n) (hc : p.Coprime q)
    (hp : p ∣ n-a) (hq : q ∣ n-a)
    (hnearP : a ≤ K*p) (hnearQ : a ≤ K*q) :
    ∃ t, 0 < t ∧ n = a + p*q*t ∧
      (t = 1 ∨ Y < t) ∧ a*a*t ≤ K*K*(n-a) := by
  have han := hs.2.1 a hsa
  obtain ⟨t,he⟩ := hc.mul_dvd_of_dvd_of_dvd hp hq
  have ht : 0 < t := by
    by_cases hz : t = 0
    · simp [hz] at he; omega
    · omega
  have hdiv : t ∣ n-a := by
    refine ⟨p*q,?_⟩
    rw [he]
    ac_rfl
  have htcope : Nat.Coprime t n :=
    (selected_coprime hs ha0 hsa).coprime_dvd_left hdiv
  have hdisj : t = 1 ∨ Y < t := by
    by_cases heq : t = 1
    · exact Or.inl heq
    · exact Or.inr (rough_of_coprime hn htcope (by omega))
  refine ⟨t,ht,by omega,hdisj,?_⟩
  have hh := Nat.mul_le_mul_right t (Nat.mul_le_mul hnearP hnearQ)
  rw [he]
  calc
    a*a*t ≤ (K*p)*(K*q)*t := hh
    _ = K*K*(p*q*t) := by ac_rfl

/-- Above the sqrt(n / Y) threshold, the only possible near pair
    has complementary quotient exactly one. -/
theorem near_pair_exact_product {n a p q K Y : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hsa : S a) (ha0 : 0 < a)
    (hn : ∀ r, Prime r → r ≤ Y → r ∣ n) (hc : p.Coprime q)
    (hp : p ∣ n-a) (hq : q ∣ n-a)
    (hnearP : a ≤ K*p) (hnearQ : a ≤ K*q)
    (hthreshold : K*K*n < a*a*(Y+1)) : n = a+p*q := by
  obtain ⟨t,ht,hnt,hcase,hbound⟩ :=
    near_pair_rough_dichotomy hs hsa ha0 hn hc hp hq hnearP hnearQ
  rcases hcase with rfl | htbig
  · simpa using hnt
  · have hlow := Nat.mul_le_mul_left (a*a) (show Y+1 ≤ t by omega)
    have hupp := Nat.mul_le_mul_left (K*K) (Nat.sub_le n a)
    omega
/-- A selected positive offset is also coprime to n; this is the
    essential two-sided congruence, since n-a ≡ -a modulo divisors of n. -/
theorem selected_offset_coprime {n a : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (ha : 0 < a) (hsa : S a) :
    Nat.Coprime a n := by
  have han := hs.2.1 a hsa
  have hn := hs.2.1 0 hs.1
  apply (coprime_iff_no_divisor a n ha (by omega)).mpr
  intro ⟨p,hp,hpa,hpn⟩
  have hdiv : p ∣ n-a := Nat.dvd_sub hpn hpa
  exact (coprime_iff_no_divisor (n-a) n (by omega) (by omega)).mp
    (selected_coprime hs ha hsa) ⟨p,hp,hdiv,hpn⟩

/-- A primorial-style anchor forbids all selected offsets between
    2 and the small-prime cutoff Y. -/
theorem no_small_selected {n a Y : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hn : ∀ r, Prime r → r ≤ Y → r ∣ n)
    (ha : 1 < a) (hay : a ≤ Y) : ¬ S a := by
  intro hsa
  have hc := selected_offset_coprime hs (by omega) hsa
  have hrough := rough_of_coprime hn hc ha
  omega

/-- Both the selected offset and its translate are Y-rough,
    except that either may equal one. -/
theorem selected_two_sided_rough {n a Y : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hsa : S a) (ha : 0 < a)
    (hn : ∀ r, Prime r → r ≤ Y → r ∣ n) :
    (a = 1 ∨ Y < a) ∧ (n-a = 1 ∨ Y < n-a) := by
  have han := hs.2.1 a hsa
  constructor
  · by_cases he : a = 1
    · exact Or.inl he
    · exact Or.inr (rough_of_coprime hn
        (selected_offset_coprime hs ha hsa) (by omega))
  · by_cases he : n-a = 1
    · exact Or.inl he
    · exact Or.inr (rough_of_coprime hn
        (selected_coprime hs ha hsa) (by omega))

/-- An exact-product owner cannot own a third coprime nonunit factor. -/
theorem exact_product_excludes_third {n a p q r : Nat}
    (he : n = a + p*q) (hc : (p*q).Coprime r)
    (hr : 1 < r) (hrdiv : r ∣ n-a) : False := by
  have hn : n-a = p*q := by omega
  rw [hn] at hrdiv
  have hg := Nat.dvd_gcd hrdiv (Nat.dvd_refl r)
  change (p*q).gcd r = 1 at hc
  rw [hc] at hg
  have := Nat.le_of_dvd (by decide : 0 < 1) hg
  omega

/-- Semiprime obstruction, with actual primality hypotheses explicit. -/
theorem near_pair_semiprime {n a p q K Y : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hsa : S a) (ha0 : 0 < a)
    (hn : ∀ r, Prime r → r ≤ Y → r ∣ n)
    (_hpp : Prime p) (_hqq : Prime q) (hc : p.Coprime q)
    (hp : p ∣ n-a) (hq : q ∣ n-a)
    (hnearP : a ≤ K*p) (hnearQ : a ≤ K*q)
    (hthreshold : K*K*n < a*a*(Y+1)) : n = a+p*q :=
  near_pair_exact_product hs hsa ha0 hn hc hp hq hnearP hnearQ hthreshold

/-- The first positive offset is unconditionally selected whenever it exists. -/
theorem one_selected {n : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hn : 1 < n) : S 1 := by
  apply (transition hs (by omega) hn).mpr
  intro ⟨a,p,ho,had,hp,hpd⟩
  have he : a = 0 := by omega
  subst a
  have hdiv := Nat.dvd_sub ho.2 hpd
  have ht : n-(n-1) = 1 := by omega
  simp only [Nat.sub_zero] at hdiv
  rw [ht] at hdiv
  have hple := Nat.le_of_dvd (by decide : 0 < 1) hdiv
  omega

/-- Exact prefix, not just a sieve upper bound: the only selected offsets
    at or below the primorial cutoff are the anchor and offset one. -/
theorem exact_small_prefix {n Y : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hn : 1 < n)
    (hp : ∀ r, Prime r → r ≤ Y → r ∣ n) :
    ∀ a, a ≤ Y → (S a ↔ a = 0 ∨ a = 1) := by
  intro a ha
  constructor
  · intro hsa
    by_cases hz : a = 0
    · exact Or.inl hz
    · by_cases ho : a = 1
      · exact Or.inr ho
      · have hpos : 1 < a := by omega
        exact False.elim ((no_small_selected hs hp hpos ha) hsa)
  · intro he
    rcases he with rfl | rfl
    · exact hs.1
    · exact one_selected hs hn

#print axioms exact_small_prefix
#print axioms one_selected

#print axioms near_pair_semiprime
#print axioms selected_two_sided_rough
#print axioms no_small_selected
#print axioms exact_product_excludes_third
#print axioms near_pair_exact_product
#print axioms near_pair_rough_dichotomy
#print axioms rough_of_coprime
#print axioms prime_factor

#print axioms full_target_transfer
#print axioms shift_unanchored
#print axioms rejection_iff_progression
#print axioms rejection_gap_bound
#print axioms collision_gap
#print axioms acquired_step
#print axioms acquisition_disjoint
#print axioms rejected_iff_hit
#print axioms deadline_prefix
#print axioms greedy_cost_exact
#print axioms greedy_schedule
#print axioms schedule_greedy
#print axioms coprime_iff_no_divisor
#print axioms canonical
#print axioms prime_acquired
#print axioms run_schedule
#print axioms transition
#print axioms owner_unique
#print axioms unique_schedule
end Erdos460Spec
