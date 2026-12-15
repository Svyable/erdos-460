/- Erdős 460 — first-escape-window closure infrastructure (standalone).
   Core-only Lean 4.36.0: no Mathlib import, builds with `lean` alone.
   Written from research/Escape.md (PR #43, head ae3ecde) read via GitHub API.
   NOT built inside the repo clone: that clone was flagged by an
   execution-risk check, so repo build/push is blocked pending Sven's go-ahead.

   Conventions (matching Challenge.lean / Escape.md, offset coordinates):
   offset `a`, `1 ≤ a < n`, mark `n - a`.  `b = true` is the anchored
   convention B(n) (initial zero, mark n must be coprime to selected marks);
   `b = false` is the unanchored convention U(n).  Weight is `∑ 1/a` over
   selected offsets, as a Rat.

   Certified here (unconditional): exact greedy definition for both
   conventions, existence by scan + uniqueness, rough marks forced,
   primorial prefix (killing, offset 1, first escape, converse),
   exact shift U(n+1) = {1} ∪ (1 + B(n)) with weight difference in (0, 1/2],
   divergence equivalence of the two conventions, elementary dyadic shell
   bound (each shell (A,2A] costs ≤ 1; dyadic tail ≤ #shells), small-prime
   charging injection with count bound.
   Conditional only, clearly labelled: the middle-band reduction assumes the
   named hypothesis `MiddleBandBound`.  That hypothesis is NOT proved here;
   the Selberg shell estimate O(1/log A) of Escape.md is NOT formalized
   (the elementary shell bound above is strictly weaker).  No resolution
   of Erdős 460 is claimed. -/

namespace Erdos460EscapeFormal

/-! ## Prime, from scratch (core Lean has no Nat.Prime) -/

def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem Prime.two_le {p : Nat} (hp : Prime p) : 2 ≤ p := hp.1

theorem exists_prime_dvd : ∀ m : Nat, 2 ≤ m → ∃ p, Prime p ∧ p ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm
    by_cases hp : Prime m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have hnot : ¬ ∀ d : Nat, d ∣ m → d = 1 ∨ d = m :=
        fun h => hp ⟨hm, h⟩
      -- extract a nontrivial divisor classically
      have hex : ∃ d : Nat, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hcon
        apply hnot
        intro d hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = m
          · exact Or.inr h2
          · exact absurd ⟨d, hd, h1, h2⟩ hcon
      obtain ⟨d, hdvd, hd1, hdm⟩ := hex
      have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · rw [h] at hdvd; simp at hdvd; omega
        · exact h
      have hd2 : 2 ≤ d := by omega
      have hdlt : d < m := by
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      obtain ⟨p, hpp, hpd⟩ := ih d hdlt hd2
      exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩

/-- Coprimality checked prime by prime. -/
theorem coprime_of_forall_prime {x y : Nat} (hx : x ≠ 0)
    (h : ∀ p : Nat, Prime p → p ∣ x → p ∣ y → False) :
    Nat.Coprime x y := by
  apply Classical.byContradiction
  intro hcop
  have hgcd_ne : Nat.gcd x y ≠ 1 := fun e => hcop e
  have hgcd_pos : 0 < Nat.gcd x y := by
    rcases Nat.eq_zero_or_pos (Nat.gcd x y) with h0 | h0
    · exfalso; apply hx
      have := Nat.gcd_dvd_left x y
      rw [h0] at this
      exact Nat.eq_zero_of_zero_dvd this
    · exact h0
  obtain ⟨p, hp, hpd⟩ := exists_prime_dvd (Nat.gcd x y) (by omega)
  exact h p hp (Nat.dvd_trans hpd (Nat.gcd_dvd_left x y))
    (Nat.dvd_trans hpd (Nat.gcd_dvd_right x y))

/-! ## Exact greedy definition, both conventions -/

/-- Offset `a` is eligible given earlier selections `sel` (offsets `< a`).
    `b = true`: anchored, mark must be coprime to `n`. -/
def Eligible (b : Bool) (n : Nat) (sel : Nat → Bool) (a : Nat) : Prop :=
  1 ≤ a ∧ a < n ∧ (b = true → Nat.Coprime (n - a) n) ∧
    ∀ c : Nat, c < a → sel c = true → Nat.Coprime (n - a) (n - c)

def Greedy (b : Bool) (n : Nat) (sel : Nat → Bool) : Prop :=
  ∀ a : Nat, sel a = true ↔ Eligible b n sel a

theorem Greedy.sel_bounds {b : Bool} {n : Nat} {sel : Nat → Bool}
    (h : Greedy b n sel) {a : Nat} (ha : sel a = true) : 1 ≤ a ∧ a < n :=
  ⟨((h a).mp ha).1, ((h a).mp ha).2.1⟩

theorem Greedy.sel_zero {b : Bool} {n : Nat} {sel : Nat → Bool}
    (h : Greedy b n sel) : sel 0 = false := by
  by_cases h0 : sel 0 = true
  · have := ((h 0).mp h0).1; omega
  · cases hsel : sel 0 with
    | false => rfl
    | true => exact absurd hsel h0

theorem Greedy.anchor_coprime {n : Nat} {sel : Nat → Bool}
    (h : Greedy true n sel) {a : Nat} (ha : sel a = true) :
    Nat.Coprime (n - a) n :=
  ((h a).mp ha).2.2.1 rfl

/-- Selected marks are pairwise coprime. -/
theorem Greedy.pairwise_coprime {b : Bool} {n : Nat} {sel : Nat → Bool}
    (h : Greedy b n sel) {a c : Nat} (ha : sel a = true) (hc : sel c = true)
    (hac : a < c) : Nat.Coprime (n - c) (n - a) :=
  ((h c).mp hc).2.2.2 a hac ha

/-! ## Existence: the scan, and uniqueness -/

/-- `scan b n k` = selected offsets among `1, …, k`, decided in order. -/
def scan (b : Bool) (n : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    if decide ((k + 1) < n ∧ (b = true → Nat.Coprime (n - (k + 1)) n) ∧
        ∀ c ∈ scan b n k, Nat.Coprime (n - (k + 1)) (n - c))
    then (k + 1) :: scan b n k
    else scan b n k

def selScan (b : Bool) (n a : Nat) : Bool := decide (a ∈ scan b n a)

theorem scan_succ_subset (b : Bool) (n k : Nat) :
    ∀ x ∈ scan b n k, x ∈ scan b n (k + 1) := by
  intro x hx
  unfold scan
  split
  · exact List.mem_cons_of_mem _ hx
  · exact hx

theorem scan_mono (b : Bool) (n : Nat) {k j : Nat} (h : k ≤ j) :
    ∀ x ∈ scan b n k, x ∈ scan b n j := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst this; exact fun x hx => hx
  | succ j ih =>
    by_cases hk : k ≤ j
    · exact fun x hx => scan_succ_subset b n j x (ih hk x hx)
    · have : k = j + 1 := by omega
      subst this; exact fun x hx => hx

theorem mem_scan_bounds (b : Bool) (n : Nat) :
    ∀ {k a : Nat}, a ∈ scan b n k → 1 ≤ a ∧ a ≤ k := by
  intro k
  induction k with
  | zero => intro a ha; simp [scan] at ha
  | succ k ih =>
    intro a ha
    unfold scan at ha
    split at ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · have := ih ha; omega
    · have := ih ha; omega

/-- Membership stabilises once the scan has passed the offset. -/
theorem mem_scan_stable (b : Bool) (n : Nat) {a k : Nat} (h : a ≤ k) :
    a ∈ scan b n k ↔ a ∈ scan b n a := by
  induction k with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Iff.rfl
  | succ k ih =>
    by_cases hak : a ≤ k
    · have ih' := ih hak
      constructor
      · intro ha
        apply ih'.mp
        unfold scan at ha
        split at ha
        · rcases List.mem_cons.mp ha with h1 | ha
          · omega
          · exact ha
        · exact ha
      · intro ha
        exact scan_succ_subset b n k a (ih'.mpr ha)
    · have : a = k + 1 := by omega
      subst this; exact Iff.rfl

theorem scan_greedy (b : Bool) (n : Nat) : Greedy b n (selScan b n) := by
  intro a
  constructor
  · intro ha
    have hmem : a ∈ scan b n a := by
      unfold selScan at ha
      exact of_decide_eq_true ha
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp [scan] at hmem
    · obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
      have hdec : (k + 1) < n ∧ (b = true → Nat.Coprime (n - (k + 1)) n) ∧
          ∀ c ∈ scan b n k, Nat.Coprime (n - (k + 1)) (n - c) := by
        unfold scan at hmem
        split at hmem
        · rename_i hcond
          exact of_decide_eq_true hcond
        · rename_i hcond
          exfalso
          have := mem_scan_bounds b n hmem
          omega
      refine ⟨by omega, hdec.1, hdec.2.1, ?_⟩
      intro c hc hselc
      apply hdec.2.2
      have hmemc : c ∈ scan b n c := of_decide_eq_true hselc
      exact scan_mono b n (by omega : c ≤ k) c hmemc
  · intro helig
    obtain ⟨ha1, han, hanch, hearlier⟩ := helig
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    unfold selScan
    rw [decide_eq_true_eq]
    unfold scan
    split
    · exact List.mem_cons_self
    · rename_i hcond
      exfalso
      apply hcond
      rw [decide_eq_true_eq]
      refine ⟨han, hanch, ?_⟩
      intro c hc
      have hc_bounds := mem_scan_bounds b n hc
      have hselc : selScan b n c = true := by
        unfold selScan
        rw [decide_eq_true_eq]
        exact (mem_scan_stable b n (by omega : c ≤ k)).mp hc
      exact hearlier c (by omega) hselc

theorem greedy_exists (b : Bool) (n : Nat) :
    ∃ sel : Nat → Bool, Greedy b n sel :=
  ⟨selScan b n, scan_greedy b n⟩

theorem greedy_unique {b : Bool} {n : Nat} {sel₁ sel₂ : Nat → Bool}
    (h₁ : Greedy b n sel₁) (h₂ : Greedy b n sel₂) : sel₁ = sel₂ := by
  funext a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    have helig : Eligible b n sel₁ a ↔ Eligible b n sel₂ a := by
      constructor <;> intro h
      · refine ⟨h.1, h.2.1, h.2.2.1, fun c hc hselc => ?_⟩
        apply h.2.2.2 c hc
        have : sel₁ c = sel₂ c := ih c hc
        rw [this]; exact hselc
      · refine ⟨h.1, h.2.1, h.2.2.1, fun c hc hselc => ?_⟩
        apply h.2.2.2 c hc
        have : sel₁ c = sel₂ c := ih c hc
        rw [← this]; exact hselc
    by_cases h1 : sel₁ a = true
    · have h2 : sel₂ a = true := (h₂ a).mpr (helig.mp ((h₁ a).mp h1))
      rw [h1, h2]
    · have h2 : sel₂ a ≠ true := by
        intro h2
        exact h1 ((h₁ a).mpr (helig.mpr ((h₂ a).mp h2)))
      cases e1 : sel₁ a with
      | false =>
        cases e2 : sel₂ a with
        | false => rfl
        | true => exact absurd e2 h2
      | true => exact absurd e1 h1

/-! ## Rough marks are forced; proper/rough dichotomy -/

/-- Mark `n - a` is rough at offset `a`: it is 1, or every prime divisor
    exceeds `a`.  Matches `Rough m (n - m)` in Challenge.lean with `m = n - a`. -/
def RoughMark (n a : Nat) : Prop :=
  n - a = 1 ∨ ∀ p : Nat, Prime p → p ∣ (n - a) → a < p

/-- Mark `n - a` is proper at offset `a`: some prime divisor is `≤ a`. -/
def ProperMark (n a : Nat) : Prop :=
  ∃ p : Nat, Prime p ∧ p ∣ (n - a) ∧ p ≤ a

theorem rough_or_proper {n a : Nat} (_h : 1 ≤ n - a) :
    RoughMark n a ∨ ProperMark n a := by
  by_cases hprop : ProperMark n a
  · exact Or.inr hprop
  · left
    by_cases h1 : n - a = 1
    · exact Or.inl h1
    · right
      intro p hp hpd
      by_cases hle : p ≤ a
      · exact absurd ⟨p, hp, hpd, hle⟩ hprop
      · omega

theorem not_rough_and_proper {n a : Nat} :
    RoughMark n a → ProperMark n a → False := by
  intro hr ⟨p, hp, hpd, hle⟩
  rcases hr with h1 | hr
  · rw [h1] at hpd
    have := Nat.le_of_dvd (by omega) hpd
    have := hp.two_le
    omega
  · have := hr p hp hpd
    omega

/-- A rough mark has no divisor `d` with `1 < d ≤ a` (for `a < n`). -/
theorem RoughMark.divisor_eq_one {n a d : Nat} (hr : RoughMark n a)
    (han : a < n) (hd : d ∣ (n - a)) (hle : d ≤ a) : d = 1 := by
  by_cases h1 : d = 1
  · exact h1
  · exfalso
    have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h] at hd
        have := Nat.eq_zero_of_zero_dvd hd
        omega
      · exact h
    obtain ⟨p, hp, hpd⟩ := exists_prime_dvd d (by omega)
    have hpm : p ∣ (n - a) := Nat.dvd_trans hpd hd
    have hple : p ≤ d := Nat.le_of_dvd hdpos hpd
    rcases hr with hm | hr
    · rw [hm] at hpm
      have := Nat.le_of_dvd (by omega) hpm
      have := hp.two_le
      omega
    · have := hr p hp hpm
      omega

/-- Rough offsets are selected in both conventions (Escape.md test 31:
    a shared prime divides the difference of the marks, resp. the offset). -/
theorem rough_forced {b : Bool} {n : Nat} {sel : Nat → Bool}
    (h : Greedy b n sel) {a : Nat} (ha1 : 1 ≤ a) (han : a < n)
    (hr : RoughMark n a) : sel a = true := by
  apply (h a).mpr
  refine ⟨ha1, han, ?_, ?_⟩
  · intro _
    apply coprime_of_forall_prime (by omega : n - a ≠ 0)
    intro p hp hpm hpn
    have hpa : p ∣ a := by
      have hsub := Nat.dvd_sub hpn hpm
      have heq : n - (n - a) = a := by omega
      rwa [heq] at hsub
    have hple : p ≤ a := Nat.le_of_dvd (by omega) hpa
    exact not_rough_and_proper hr ⟨p, hp, hpm, hple⟩
  · intro c hc hselc
    have hc_bounds := h.sel_bounds hselc
    apply coprime_of_forall_prime (by omega : n - a ≠ 0)
    intro p hp hpm hpc
    have hpdiff : p ∣ (a - c) := by
      have hsub := Nat.dvd_sub hpc hpm
      have heq : (n - c) - (n - a) = a - c := by omega
      rwa [heq] at hsub
    have hple : p ≤ a - c := Nat.le_of_dvd (by omega) hpdiff
    exact not_rough_and_proper hr ⟨p, hp, hpm, by omega⟩

/-- Offset 1 always survives when `n ≥ 2`, both conventions. -/
theorem offset_one_selected {b : Bool} {n : Nat} {sel : Nat → Bool}
    (h : Greedy b n sel) (hn : 2 ≤ n) : sel 1 = true := by
  apply rough_forced h (by omega) (by omega)
  right
  intro p hp _
  have := hp.two_le
  omega

/-! ## Primorial prefix: killing, first escape, converse -/

def PrimorialThrough (D n : Nat) : Prop :=
  ∀ p : Nat, Prime p → p ≤ D → p ∣ n

/-- Anchored: if every prime `≤ D` divides `n`, no offset `2 ≤ a ≤ D`
    is selected. -/
theorem primorial_blocks {n D : Nat} {sel : Nat → Bool}
    (h : Greedy true n sel) (hprim : PrimorialThrough D n)
    {a : Nat} (ha2 : 2 ≤ a) (haD : a ≤ D) (_han : a < n) :
    sel a = false := by
  by_cases hsel : sel a = true
  · exfalso
    obtain ⟨p, hp, hpa⟩ := exists_prime_dvd a ha2
    have hple : p ≤ a := Nat.le_of_dvd (by omega) hpa
    have hpn : p ∣ n := hprim p hp (by omega)
    have hpm : p ∣ (n - a) := Nat.dvd_sub hpn hpa
    have hcop := h.anchor_coprime hsel
    have hpgcd : p ∣ Nat.gcd (n - a) n := Nat.dvd_gcd hpm hpn
    rw [hcop] at hpgcd
    have := Nat.le_of_dvd (by omega) hpgcd
    have := hp.two_le
    omega
  · cases e : sel a with
    | false => rfl
    | true => exact absurd e hsel

/-- First escape: if `q` is prime, `q < n`, every prime `< q` divides `n`,
    and `q ∤ n`, then offset `q` is selected (anchored).  In particular the
    least prime not dividing `n` escapes, when it is `< n`. -/
theorem first_escape {n q : Nat} {sel : Nat → Bool}
    (h : Greedy true n sel) (hq : Prime q) (hqn : q < n)
    (hbelow : ∀ p : Nat, Prime p → p < q → p ∣ n)
    (hqn_dvd : ¬ q ∣ n) : sel q = true := by
  apply (h q).mpr
  have hq2 := hq.two_le
  refine ⟨by omega, hqn, fun _ => ?_, ?_⟩
  · -- anchor: a common prime divides q, hence equals q, contradiction
    apply coprime_of_forall_prime (by omega : n - q ≠ 0)
    intro p hp hpm hpn
    have hpq : p ∣ q := by
      have hsub := Nat.dvd_sub hpn hpm
      have heq : n - (n - q) = q := by omega
      rwa [heq] at hsub
    rcases hq.2 p hpq with h1 | h1
    · have := hp.two_le; omega
    · exact hqn_dvd (h1 ▸ hpn)
  · intro c hc hselc
    have hc_bounds := h.sel_bounds hselc
    have hc1 : c = 1 := by
      apply Classical.byContradiction
      intro hcne
      have hc2 : 2 ≤ c := by omega
      obtain ⟨p, hp, hpc⟩ := exists_prime_dvd c hc2
      have hple : p ≤ c := Nat.le_of_dvd (by omega) hpc
      have hpn : p ∣ n := hbelow p hp (by omega)
      have hpm : p ∣ (n - c) := Nat.dvd_sub hpn hpc
      have hcop := h.anchor_coprime hselc
      have hpgcd : p ∣ Nat.gcd (n - c) n := Nat.dvd_gcd hpm hpn
      rw [hcop] at hpgcd
      have := Nat.le_of_dvd (by omega) hpgcd
      have := hp.two_le
      omega
    subst hc1
    -- coprime to mark n - 1: a common prime divides q - 1, so is < q,
    -- hence divides n, but also n - 1: contradiction
    apply coprime_of_forall_prime (by omega : n - q ≠ 0)
    intro p hp hpm hp1
    have hpq1 : p ∣ (q - 1) := by
      have hsub := Nat.dvd_sub hp1 hpm
      have heq : (n - 1) - (n - q) = q - 1 := by omega
      rwa [heq] at hsub
    have hple : p ≤ q - 1 := by
      by_cases hq1 : q - 1 = 0
      · omega
      · exact Nat.le_of_dvd (by omega) hpq1
    have hpn : p ∣ n := hbelow p hp (by omega)
    have hp1' : p ∣ 1 := by
      have hsub := Nat.dvd_sub hpn hp1
      have heq : n - (n - 1) = 1 := by omega
      rwa [heq] at hsub
    have := Nat.le_of_dvd (by omega) hp1'
    have := hp.two_le
    omega

/-- Converse: if no offset `2 ≤ a ≤ D` is selected (anchored, `D < n`),
    then every prime `≤ D` divides `n`.  With `primorial_blocks`, the
    anchored prefix through `D` is exactly `{1}` iff the primorial
    through `D` divides `n` (for `2 ≤ D < n`). -/
theorem primorial_of_no_escape {n D : Nat} {sel : Nat → Bool}
    (h : Greedy true n sel) (hDn : D < n)
    (hnone : ∀ a : Nat, 2 ≤ a → a ≤ D → sel a = false) :
    PrimorialThrough D n := by
  intro p
  induction p using Nat.strongRecOn with
  | _ p ih =>
    intro hp hpD
    by_cases hpn : p ∣ n
    · exact hpn
    · exfalso
      have hsel : sel p = true := by
        apply first_escape h hp (by omega) _ hpn
        intro r hr hrp
        exact ih r hrp hr (by omega)
      have hfalse := hnone p hp.two_le hpD
      rw [hsel] at hfalse
      exact Bool.noConfusion hfalse

theorem primorial_prefix_iff {n D : Nat} {sel : Nat → Bool}
    (h : Greedy true n sel) (hD : 2 ≤ D) (hDn : D < n) :
    PrimorialThrough D n ↔
      sel 1 = true ∧ ∀ a : Nat, 2 ≤ a → a ≤ D → sel a = false := by
  constructor
  · intro hprim
    exact ⟨offset_one_selected h (by omega),
      fun a ha2 haD => primorial_blocks h hprim ha2 haD (by omega)⟩
  · intro ⟨_, hnone⟩
    exact primorial_of_no_escape h hDn hnone

/-! ## Rat helpers (core only) -/

theorem rat_inv_le_inv {a b : Rat} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) :
    b⁻¹ ≤ a⁻¹ := by
  have hb0 : b ≠ 0 := by intro e; rw [e] at hb; grind
  have ha0 : a ≠ 0 := by intro e; rw [e] at ha; grind
  have h1 : b⁻¹ * a ≤ b⁻¹ * b := Rat.mul_le_mul_of_nonneg_left h (by
    have := Rat.inv_pos.mpr hb; grind)
  rw [Rat.inv_mul_cancel b hb0] at h1
  have h2 : (b⁻¹ * a) * a⁻¹ ≤ 1 * a⁻¹ :=
    Rat.mul_le_mul_of_nonneg_right h1 (by have := Rat.inv_pos.mpr ha; grind)
  have e : (b⁻¹ * a) * a⁻¹ = b⁻¹ := by grind [Rat.mul_inv_cancel a ha0]
  rw [e, Rat.one_mul] at h2
  exact h2

theorem rat_natCast_pos {a : Nat} (h : 1 ≤ a) : (0 : Rat) < (a : Rat) :=
  Rat.natCast_pos.mpr (by omega)

theorem rat_natCast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) :=
  Rat.natCast_le_natCast.mpr h

theorem one_div_le_one_div {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    (1 : Rat) / (b : Rat) ≤ 1 / (a : Rat) := by
  have hb : 1 ≤ b := by omega
  have h := rat_inv_le_inv (rat_natCast_pos ha) (rat_natCast_pos hb)
    (rat_natCast_le hab)
  grind

theorem one_div_pos {a : Nat} (ha : 1 ≤ a) : (0 : Rat) < 1 / (a : Rat) := by
  have h := Rat.inv_pos.mpr (rat_natCast_pos ha)
  grind

theorem one_div_nonneg (a : Nat) : (0 : Rat) ≤ 1 / (a : Rat) := by
  by_cases ha : a = 0
  · subst ha; grind
  · have := one_div_pos (a := a) (by omega); grind

/-! ## Weights -/

def term (sel : Nat → Bool) (a : Nat) : Rat :=
  if sel a = true then 1 / (a : Rat) else 0

/-- Shifted term `1/(a+1)`, for the shift identity. -/
def termShift (sel : Nat → Bool) (a : Nat) : Rat :=
  if sel a = true then 1 / ((a : Rat) + 1) else 0

/-- `W sel k = ∑_{a=1}^{k} term sel a`.  Selected weight at `n` is
    `W sel (n-1)`. -/
def W (sel : Nat → Bool) : Nat → Rat
  | 0 => 0
  | k + 1 => W sel k + term sel (k + 1)

def S (sel : Nat → Bool) : Nat → Rat
  | 0 => 0
  | k + 1 => S sel k + termShift sel (k + 1)

/-- `I sel lo len = ∑_{a=lo+1}^{lo+len} term sel a` (interval weight). -/
def I (sel : Nat → Bool) (lo : Nat) : Nat → Rat
  | 0 => 0
  | len + 1 => I sel lo len + term sel (lo + len + 1)

theorem term_nonneg (sel : Nat → Bool) (a : Nat) : 0 ≤ term sel a := by
  unfold term
  split
  · exact one_div_nonneg a
  · grind

theorem termShift_nonneg (sel : Nat → Bool) (a : Nat) :
    0 ≤ termShift sel a := by
  unfold termShift
  split
  · have h : (0 : Rat) < 1 / ((a : Rat) + 1) := by
      have h1 : (0 : Rat) < (a : Rat) + 1 := by
        have h2 : (0 : Rat) ≤ (a : Rat) := by
          have := rat_natCast_le (Nat.zero_le a); simpa using this
        grind
      have h3 := Rat.inv_pos.mpr h1
      grind
    grind
  · grind

theorem W_nonneg (sel : Nat → Bool) : ∀ k, 0 ≤ W sel k := by
  intro k; induction k with
  | zero => show (0:Rat) ≤ 0; grind
  | succ k ih =>
    show 0 ≤ W sel k + term sel (k + 1)
    have := term_nonneg sel (k + 1); grind

theorem S_nonneg (sel : Nat → Bool) : ∀ k, 0 ≤ S sel k := by
  intro k; induction k with
  | zero => show (0:Rat) ≤ 0; grind
  | succ k ih =>
    show 0 ≤ S sel k + termShift sel (k + 1)
    have := termShift_nonneg sel (k + 1); grind

theorem I_nonneg (sel : Nat → Bool) (lo : Nat) : ∀ len, 0 ≤ I sel lo len := by
  intro len; induction len with
  | zero => show (0:Rat) ≤ 0; grind
  | succ len ih =>
    show 0 ≤ I sel lo len + term sel (lo + len + 1)
    have := term_nonneg sel (lo + len + 1); grind

/-- Primorial prefix weight is exactly 1 (offset 1 only). -/
theorem W_prefix_eq_one {sel : Nat → Bool} :
    ∀ D : Nat, 1 ≤ D → sel 1 = true →
      (∀ a : Nat, 2 ≤ a → a ≤ D → sel a = false) → W sel D = 1 := by
  intro D
  induction D with
  | zero => intro h; omega
  | succ D ih =>
    intro hD h1 hnone
    by_cases hD0 : D = 0
    · subst hD0
      show W sel 0 + term sel 1 = 1
      unfold term
      simp only [h1, ite_true]
      show (0:Rat) + 1 / ((1:Nat):Rat) = 1
      grind
    · have ih' := ih (by omega) h1 (fun a ha2 haD => hnone a ha2 (by omega))
      show W sel D + term sel (D + 1) = 1
      have hterm : term sel (D + 1) = 0 := by
        unfold term
        have hf := hnone (D + 1) (by omega) (by omega)
        simp [hf]
      rw [ih', hterm]; grind

theorem primorial_weight_eq_one {n D : Nat} {sel : Nat → Bool}
    (h : Greedy true n sel) (hprim : PrimorialThrough D n)
    (hD : 1 ≤ D) (hDn : D < n) : W sel D = 1 := by
  apply W_prefix_eq_one D hD (offset_one_selected h (by omega))
  intro a ha2 haD
  exact primorial_blocks h hprim ha2 haD (by omega)

/-! ## Exact shift: U(n+1) = {1} ∪ (1 + B(n)) -/

theorem shift_equivalence {n : Nat} {selU selB : Nat → Bool}
    (hU : Greedy false (n + 1) selU) (hB : Greedy true n selB)
    (hn : 2 ≤ n) :
    selU 1 = true ∧
      ∀ a : Nat, 1 ≤ a → (selU (a + 1) = true ↔ selB a = true) := by
  have hU1 : selU 1 = true := offset_one_selected hU (by omega)
  refine ⟨hU1, ?_⟩
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro ha1
    constructor
    · intro hselU
      have heligU := (hU (a + 1)).mp hselU
      have han : a < n := by have := heligU.2.1; omega
      apply (hB a).mpr
      refine ⟨ha1, han, fun _ => ?_, ?_⟩
      · have hcop := heligU.2.2.2 1 (by omega) hU1
        have e1 : (n + 1) - (a + 1) = n - a := by omega
        have e2 : (n + 1) - 1 = n := by omega
        rwa [e1, e2] at hcop
      · intro c hc hselBc
        have hc1 : 1 ≤ c := by
          by_cases hc0 : c = 0
          · subst hc0
            rw [hB.sel_zero] at hselBc
            exact Bool.noConfusion hselBc
          · omega
        have hselUc : selU (c + 1) = true := (ih c hc hc1).mpr hselBc
        have hcop := heligU.2.2.2 (c + 1) (by omega) hselUc
        have e1 : (n + 1) - (a + 1) = n - a := by omega
        have e2 : (n + 1) - (c + 1) = n - c := by omega
        rwa [e1, e2] at hcop
    · intro hselB
      have heligB := (hB a).mp hselB
      have han : a < n := heligB.2.1
      apply (hU (a + 1)).mpr
      refine ⟨by omega, by omega, fun hfalse => by
        exact Bool.noConfusion hfalse, ?_⟩
      intro c hc hselUc
      have hc_bounds := hU.sel_bounds hselUc
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      by_cases hd0 : d = 0
      · subst hd0
        have hcop := heligB.2.2.1 rfl
        have e1 : (n + 1) - (a + 1) = n - a := by omega
        have e2 : (n + 1) - (0 + 1) = n := by omega
        rwa [e1, e2]
      · have hd1 : 1 ≤ d := by omega
        have hselBd : selB d = true := (ih d (by omega) hd1).mp hselUc
        have hcop := heligB.2.2.2 d (by omega) hselBd
        have e1 : (n + 1) - (a + 1) = n - a := by omega
        have e2 : (n + 1) - (d + 1) = n - d := by omega
        rwa [e1, e2]

theorem W_shift_eq {selU selB : Nat → Bool} (hU1 : selU 1 = true)
    (hshift : ∀ a : Nat, 1 ≤ a → (selU (a + 1) = true ↔ selB a = true)) :
    ∀ k : Nat, W selU (k + 1) = 1 + S selB k := by
  intro k
  induction k with
  | zero =>
    show W selU 0 + term selU 1 = 1 + S selB 0
    unfold term
    simp only [hU1, ite_true]
    show (0:Rat) + 1 / ((1:Nat):Rat) = 1 + 0
    grind
  | succ k ih =>
    have hterm : term selU (k + 1 + 1) = termShift selB (k + 1) := by
      unfold term termShift
      by_cases hsel : selB (k + 1) = true
      · have hselU : selU (k + 1 + 1) = true :=
          (hshift (k + 1) (by omega)).mpr hsel
        simp only [hselU, hsel, ite_true]
        have hcast : ((k + 1 + 1 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + 1 := by
          grind
        rw [hcast]
      · have hselU : ¬ selU (k + 1 + 1) = true := by
          intro h
          exact hsel ((hshift (k + 1) (by omega)).mp h)
        simp [hselU, hsel]
    show W selU (k + 1) + term selU (k + 1 + 1) = 1 + (S selB k + termShift selB (k + 1))
    rw [ih, hterm]
    grind

/-- `W - S`: the telescoping deficit in the shift weight identity. -/
def Dsum (sel : Nat → Bool) (k : Nat) : Rat := W sel k - S sel k

theorem term_sub_termShift_nonneg (sel : Nat → Bool) {a : Nat} (ha : 1 ≤ a) :
    0 ≤ term sel a - termShift sel a := by
  unfold term termShift
  by_cases hsel : sel a = true
  · simp only [hsel, ite_true]
    have hcast : ((a : Rat) + 1) = ((a + 1 : Nat) : Rat) := by grind
    have h := one_div_le_one_div ha (a := a) (b := a + 1) (by omega)
    rw [← hcast] at h
    grind
  · simp only [hsel, Bool.false_eq_true, ite_false]
    grind

theorem term_sub_termShift_le (sel : Nat → Bool) {a : Nat} (_ha : 1 ≤ a) :
    term sel a - termShift sel a ≤ 1 / (a : Rat) - 1 / ((a : Rat) + 1) := by
  unfold term termShift
  by_cases hsel : sel a = true
  · simp only [hsel, ite_true]
    grind
  · simp only [hsel, Bool.false_eq_true, ite_false]
    have h1 := one_div_nonneg a
    have hle : 1 / ((a : Rat) + 1) ≤ 1 / (a : Rat) := by
      have hcast : ((a : Rat) + 1) = ((a + 1 : Nat) : Rat) := by grind
      rw [hcast]
      exact one_div_le_one_div _ha (by omega)
    have h2 : (0 : Rat) ≤ 1 / ((a : Rat) + 1) := by
      have hcast : ((a : Rat) + 1) = ((a + 1 : Nat) : Rat) := by grind
      rw [hcast]
      exact one_div_nonneg (a + 1)
    grind

theorem Dsum_nonneg (sel : Nat → Bool) : ∀ k, 0 ≤ Dsum sel k := by
  intro k; induction k with
  | zero => unfold Dsum; show (0:Rat) ≤ (0:Rat) - 0; grind
  | succ k ih =>
    have hstep : Dsum sel (k + 1) =
        Dsum sel k + (term sel (k + 1) - termShift sel (k + 1)) := by
      unfold Dsum
      show (W sel k + term sel (k + 1)) - (S sel k + termShift sel (k + 1)) = _
      grind
    rw [hstep]
    have := term_sub_termShift_nonneg sel (a := k + 1) (by omega)
    grind

theorem Dsum_le_telescope (sel : Nat → Bool) :
    ∀ k, Dsum sel k ≤ 1 - 1 / ((k : Rat) + 1) := by
  intro k; induction k with
  | zero => unfold Dsum; show (0:Rat) - 0 ≤ 1 - 1 / (((0:Nat):Rat) + 1); grind
  | succ k ih =>
    have hstep : Dsum sel (k + 1) =
        Dsum sel k + (term sel (k + 1) - termShift sel (k + 1)) := by
      unfold Dsum
      show (W sel k + term sel (k + 1)) - (S sel k + termShift sel (k + 1)) = _
      grind
    have hle := term_sub_termShift_le sel (a := k + 1) (by omega)
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    rw [hcast] at hle
    have hcast2 : (((k + 1 : Nat) : Rat) + 1) = ((k : Rat) + 1) + 1 := by
      rw [hcast]
    rw [hstep]
    -- goal in terms of ((k+1 : Nat) : Rat); rewrite it via hcast
    rw [hcast]
    grind

theorem Dsum_ge_half {sel : Nat → Bool} (h1 : sel 1 = true) :
    ∀ k, 1 ≤ k → (1 : Rat) / 2 ≤ Dsum sel k := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk
    by_cases hk0 : k = 0
    · subst hk0
      unfold Dsum
      show (W sel 0 + term sel 1) - (S sel 0 + termShift sel 1) ≥ 1 / 2
      unfold term termShift
      simp only [h1, ite_true]
      show (0:Rat) + 1 / ((1:Nat):Rat) - ((0:Rat) + 1 / (((1:Nat):Rat) + 1)) ≥ 1 / 2
      grind
    · have ih' := ih (by omega)
      have hstep : Dsum sel (k + 1) =
          Dsum sel k + (term sel (k + 1) - termShift sel (k + 1)) := by
        unfold Dsum
        show (W sel k + term sel (k + 1)) - (S sel k + termShift sel (k + 1)) = _
        grind
      rw [hstep]
      have := term_sub_termShift_nonneg sel (a := k + 1) (by omega)
      grind

/-- Shift weight difference: with `selU` unanchored-greedy at `n + 1` and
    `selB` anchored-greedy at `n`, `n ≥ 2`:
    `0 < W selU n - W selB (n-1) ≤ 1/2`, i.e. unanchored weight at `n+1`
    minus anchored weight at `n` lies in `(0, 1/2]`. -/
theorem shift_weight_diff {n : Nat} {selU selB : Nat → Bool}
    (hU : Greedy false (n + 1) selU) (hB : Greedy true n selB)
    (hn : 2 ≤ n) :
    0 < W selU n - W selB (n - 1) ∧ W selU n - W selB (n - 1) ≤ 1 / 2 := by
  obtain ⟨hU1, hshift⟩ := shift_equivalence hU hB hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hW : W selU (m + 1) = 1 + S selB m := W_shift_eq hU1 hshift m
  have hD_nonneg := Dsum_nonneg selB m
  have hD_le := Dsum_le_telescope selB m
  have hD_ge := Dsum_ge_half (offset_one_selected hB (by omega)) m hm
  have hpos : (0 : Rat) < 1 / ((m : Rat) + 1) := by
    have hcast : ((m : Rat) + 1) = ((m + 1 : Nat) : Rat) := by grind
    rw [hcast]
    exact one_div_pos (by omega)
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub, hW]
  unfold Dsum at hD_nonneg hD_le hD_ge
  constructor <;> grind

/-! ## Divergence equivalence of the two conventions -/

def Unbounded (f : Nat → Rat) : Prop :=
  ∀ C : Rat, ∃ N : Nat, ∀ n : Nat, N ≤ n → C ≤ f n

/-- Full divergence for B iff full divergence for U (Escape.md: "Full
    divergence is equivalent"), via the bounded shift difference. -/
theorem unbounded_iff {selB selU : Nat → Nat → Bool}
    (hB : ∀ n, Greedy true n (selB n))
    (hU : ∀ n, Greedy false n (selU n)) :
    Unbounded (fun n => W (selB n) (n - 1)) ↔
      Unbounded (fun n => W (selU n) (n - 1)) := by
  constructor
  · intro hC C
    obtain ⟨N, hN⟩ := hC C
    refine ⟨N + 3, fun m hm => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn : 2 ≤ n := by omega
    have hdiff := (shift_weight_diff (hU (n + 1)) (hB n) hn).1
    have hBn : C ≤ W (selB n) (n - 1) := hN n (by omega)
    have hsub : n + 1 - 1 = n := by omega
    show C ≤ W (selU (n + 1)) (n + 1 - 1)
    rw [hsub]
    grind
  · intro hC C
    obtain ⟨N, hN⟩ := hC (C + 1 / 2)
    refine ⟨N + 2, fun n hn => ?_⟩
    have hn2 : 2 ≤ n := by omega
    have hdiff := (shift_weight_diff (hU (n + 1)) (hB n) hn2).2
    have hUn : C + 1 / 2 ≤ W (selU (n + 1)) (n + 1 - 1) := hN (n + 1) (by omega)
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub] at hUn
    show C ≤ W (selB n) (n - 1)
    grind

theorem unbounded_scan_iff :
    Unbounded (fun n => W (selScan true n) (n - 1)) ↔
      Unbounded (fun n => W (selScan false n) (n - 1)) :=
  unbounded_iff (fun n => scan_greedy true n) (fun n => scan_greedy false n)

/-! ## Elementary shell bound (weaker than Selberg; unconditional) -/

theorem I_split (sel : Nat → Bool) (lo : Nat) :
    ∀ len₁ len₂ : Nat,
      I sel lo (len₁ + len₂) = I sel lo len₁ + I sel (lo + len₁) len₂ := by
  intro len₁ len₂
  induction len₂ with
  | zero =>
    simp only [Nat.add_zero]
    show I sel lo len₁ = I sel lo len₁ + 0
    grind
  | succ len₂ ih =>
    have e1 : len₁ + (len₂ + 1) = (len₁ + len₂) + 1 := by omega
    rw [e1]
    show I sel lo (len₁ + len₂) + term sel (lo + (len₁ + len₂) + 1) =
      I sel lo len₁ + (I sel (lo + len₁) len₂ + term sel (lo + len₁ + len₂ + 1))
    rw [ih]
    have e2 : lo + (len₁ + len₂) + 1 = lo + len₁ + len₂ + 1 := by omega
    rw [e2]
    grind

theorem I_mono_len (sel : Nat → Bool) (lo : Nat) {len₁ len₂ : Nat}
    (h : len₁ ≤ len₂) : I sel lo len₁ ≤ I sel lo len₂ := by
  obtain ⟨d, rfl⟩ : ∃ d, len₂ = len₁ + d := ⟨len₂ - len₁, by omega⟩
  rw [I_split]
  have := I_nonneg sel (lo + len₁) d
  grind

theorem W_eq_I (sel : Nat → Bool) : ∀ k, W sel k = I sel 0 k := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    show W sel k + term sel (k + 1) = I sel 0 k + term sel (0 + k + 1)
    have e : 0 + k + 1 = k + 1 := by omega
    rw [e, ih]

theorem term_le_of_gt (sel : Nat → Bool) {A a : Nat} (h : A < a) :
    term sel a ≤ 1 / ((A : Rat) + 1) := by
  have hcast : ((A : Rat) + 1) = ((A + 1 : Nat) : Rat) := by grind
  rw [hcast]
  unfold term
  by_cases hsel : sel a = true
  · simp only [hsel, ite_true]
    exact one_div_le_one_div (by omega) (by omega)
  · simp only [hsel, Bool.false_eq_true, ite_false]
    exact one_div_nonneg (A + 1)

/-- Shell bound: interval weight over `(A, A+len]` is at most
    `len / (A+1)`.  No admissibility needed. -/
theorem I_shell_le (sel : Nat → Bool) (A : Nat) :
    ∀ len : Nat, I sel A len ≤ (len : Rat) * (1 / ((A : Rat) + 1)) := by
  intro len; induction len with
  | zero => show (0:Rat) ≤ (0:Nat) * (1 / ((A:Rat)+1)); grind
  | succ len ih =>
    show I sel A len + term sel (A + len + 1) ≤ _
    have hterm := term_le_of_gt sel (A := A) (a := A + len + 1) (by omega)
    have hcast : ((len + 1 : Nat) : Rat) = (len : Rat) + 1 := by grind
    rw [hcast]
    grind

/-- Each dyadic shell `(A, 2A]` costs at most 1.  (Escape.md's Selberg
    bound `O(1/log A)` is stronger and is NOT formalized here.) -/
theorem I_shell_le_one (sel : Nat → Bool) (A : Nat) :
    I sel A A ≤ 1 := by
  have h := I_shell_le sel A A
  have hA : (A : Rat) * (1 / ((A : Rat) + 1)) ≤ 1 := by
    have hpos : (0 : Rat) < (A : Rat) + 1 := by
      have h2 : (0 : Rat) ≤ (A : Rat) := by
        have := rat_natCast_le (Nat.zero_le A); simpa using this
      grind
    have hnn : (0 : Rat) ≤ 1 / ((A : Rat) + 1) := by
      have h3 := Rat.inv_pos.mpr hpos; grind
    have hle : (A : Rat) ≤ (A : Rat) + 1 := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_right hle hnn
    have hcancel : ((A : Rat) + 1) * (1 / ((A : Rat) + 1)) = 1 := by
      have hne : (A : Rat) + 1 ≠ 0 := by grind
      grind [Rat.mul_inv_cancel ((A : Rat) + 1) hne]
    grind
  grind

/-- Dyadic tail: weight on `(Y, 2^k Y]` is at most `k` (one per shell). -/
theorem I_dyadic_le (sel : Nat → Bool) :
    ∀ (k Y : Nat), 1 ≤ Y → I sel Y ((2 ^ k - 1) * Y) ≤ (k : Rat) := by
  intro k
  induction k with
  | zero =>
    intro Y _
    show I sel Y ((2^0 - 1) * Y) ≤ ((0:Nat):Rat)
    have e : (2^0 - 1) * Y = 0 := by simp
    rw [e]
    show (0:Rat) ≤ ((0:Nat):Rat)
    grind
  | succ k ih =>
    intro Y hY
    have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by omega : 0 < 2)
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ k = t + 1 := ⟨2 ^ k - 1, by omega⟩
    have hlen : (2 ^ (k + 1) - 1) * Y = (2 ^ k - 1) * Y + 2 ^ k * Y := by
      rw [Nat.pow_succ, ht]
      have e : (t + 1) * 2 - 1 = 2 * t + 1 := by omega
      rw [e]
      have e2 : t + 1 - 1 = t := by omega
      rw [e2]
      grind
    rw [hlen, I_split]
    have h1 := ih Y hY
    have hlo : Y + (2 ^ k - 1) * Y = 2 ^ k * Y := by
      rw [ht]
      have e2 : t + 1 - 1 = t := by omega
      rw [e2]
      grind
    rw [hlo]
    have h2 := I_shell_le_one sel (2 ^ k * Y)
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    rw [hcast]
    grind

/-! ## Small-prime charging injection (Escape.md test 11) -/

theorem prime_choice_injective {l : List Nat} {f : Nat → Nat}
    (hcop : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Nat.Coprime x y)
    (hprime : ∀ x ∈ l, Prime (f x))
    (hdvd : ∀ x ∈ l, f x ∣ x) :
    ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  intro x hx y hy hxy
  by_cases hne : x = y
  · exact hne
  exfalso
  have h1 : Nat.Coprime x y := hcop x hx y hy hne
  have hdvd_y : f x ∣ y := hxy ▸ hdvd y hy
  have hgcd : f x ∣ Nat.gcd x y := Nat.dvd_gcd (hdvd x hx) hdvd_y
  rw [h1] at hgcd
  have hle := Nat.le_of_dvd (by omega) hgcd
  have h2 := (hprime x hx).two_le
  omega

/-- Charged marks (pairwise coprime, each carrying a chosen prime factor
    `≤ z`) number at most `z - 1` for `z ≥ 2`: the chosen primes are
    distinct and lie in `[2, z]`.  In a shell `(A, 2A]` this bounds the
    marks with a prime factor `≤ z`, as in Escape.md's sieve step. -/
theorem charged_count_le {l : List Nat} {f : Nat → Nat} {z : Nat}
    (hz : 2 ≤ z)
    (hnd : l.Nodup)
    (hcop : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Nat.Coprime x y)
    (hprime : ∀ x ∈ l, Prime (f x))
    (hdvd : ∀ x ∈ l, f x ∣ x)
    (hle : ∀ x ∈ l, f x ≤ z) :
    l.length ≤ z - 1 := by
  have hmap_nd : (l.map f).Nodup := by
    induction l with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons]
      constructor
      · intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨y, hy, hfy⟩ := hmem
        have hay : a = y := prime_choice_injective hcop hprime hdvd
          a (by simp) y (by simp [hy]) hfy.symm
        exact hnd.1 (hay ▸ hy)
      · exact ih hnd.2
          (fun x hx y hy => hcop x (by simp [hx]) y (by simp [hy]))
          (fun x hx => hprime x (by simp [hx]))
          (fun x hx => hdvd x (by simp [hx]))
          (fun x hx => hle x (by simp [hx]))
  have hsubset : l.map f ⊆ List.range' 2 (z - 1) := by
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    rw [List.mem_range']
    refine ⟨f x - 2, by have := (hprime x hx).two_le; have := hle x hx; omega, ?_⟩
    have := (hprime x hx).two_le
    omega
  have hlen := List.Nodup.length_le_of_subset hmap_nd hsubset
  rw [List.length_map, List.length_range'] at hlen
  exact hlen

/-! ## Middle-band reduction — CONDITIONAL on a named hypothesis

    `MiddleBandBound` below is the open middle-band estimate of Escape.md
    (selected weight on `Y < a ≤ M`, e.g. `M ≈ √n` along primorial starts).
    It is assumed, NOT proved.  Everything in this section is conditional
    on it; no unconditional bound or resolution is claimed. -/

def MiddleBandBound (sel : Nat → Bool) (Y M : Nat) (C : Rat) : Prop :=
  I sel Y (M - Y) ≤ C

theorem total_decomp (sel : Nat → Bool) {Y M K : Nat}
    (hYM : Y ≤ M) (hMK : M ≤ K) :
    W sel K = W sel Y + I sel Y (M - Y) + I sel M (K - M) := by
  have e1 : K = Y + (K - Y) := by omega
  have e2 : K - Y = (M - Y) + (K - M) := by omega
  calc W sel K = I sel 0 K := W_eq_I sel K
    _ = I sel 0 Y + I sel Y (K - Y) := by
        have hcong : I sel 0 K = I sel 0 (Y + (K - Y)) := congrArg (I sel 0) e1
        rw [hcong, I_split]
        simp only [Nat.zero_add]
    _ = W sel Y + I sel Y (M - Y) + I sel M (K - M) := by
        rw [e2, I_split, ← W_eq_I]
        have e3 : Y + (M - Y) = M := by omega
        rw [e3]
        grind

/-- Middle weight is part of total weight: middle-band divergence along
    any sequence forces total divergence along it. -/
theorem middle_le_total (sel : Nat → Bool) {Y M K : Nat}
    (hYM : Y ≤ M) (hMK : M ≤ K) :
    I sel Y (M - Y) ≤ W sel K := by
  rw [total_decomp sel hYM hMK]
  have h1 := W_nonneg sel Y
  have h2 := I_nonneg sel M (K - M)
  grind

theorem tail_le_of_dyadic (sel : Nat → Bool) {M K t : Nat}
    (hM : 1 ≤ M) (hK : K ≤ 2 ^ t * M) :
    I sel M (K - M) ≤ (t : Rat) := by
  have hpow_pos : 0 < 2 ^ t := Nat.pow_pos (by omega : 0 < 2)
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ t = s + 1 := ⟨2 ^ t - 1, by omega⟩
  have hlen : K - M ≤ (2 ^ t - 1) * M := by
    rw [hs] at hK ⊢
    have e : s + 1 - 1 = s := by omega
    rw [e]
    have e2 : (s + 1) * M = s * M + M := by grind
    omega
  exact Rat.le_trans (I_mono_len sel M hlen) (I_dyadic_le sel t M hM)

/-- CONDITIONAL reduction: assuming the named `MiddleBandBound` hypothesis
    (open, not proved here), total weight is at most
    `prefix + C + (#dyadic tail shells)`. -/
theorem middle_band_reduction (sel : Nat → Bool) {Y M K t : Nat} {C : Rat}
    (hYM : Y ≤ M) (hMK : M ≤ K) (hM : 1 ≤ M) (hK : K ≤ 2 ^ t * M)
    (hmiddle : MiddleBandBound sel Y M C) :
    W sel K ≤ W sel Y + C + (t : Rat) := by
  rw [total_decomp sel hYM hMK]
  have htail := tail_le_of_dyadic sel hM hK
  unfold MiddleBandBound at hmiddle
  grind

/-- CONDITIONAL primorial form: at a primorial start (prefix weight 1),
    assuming `MiddleBandBound` on `(Y, M]`, the full anchored weight
    `W sel (n-1)` is at most `1 + C + t`.  The hypothesis is the missing
    lemma of Escape.md; the elementary dyadic tail contributes `t`, where
    Selberg would give `O(1)` for `M = n^θ`.  Not an unconditional result. -/
theorem primorial_middle_band_reduction {n Y M t : Nat} {sel : Nat → Bool}
    {C : Rat}
    (h : Greedy true n sel) (hprim : PrimorialThrough Y n)
    (hY : 1 ≤ Y) (hYM : Y ≤ M) (hM : 1 ≤ M)
    (hMn : M ≤ n - 1) (hK : n - 1 ≤ 2 ^ t * M)
    (hmiddle : MiddleBandBound sel Y M C) :
    W sel (n - 1) ≤ 1 + C + (t : Rat) := by
  have hYn : Y < n := by omega
  have hprefix := primorial_weight_eq_one h hprim hY hYn
  have hred := middle_band_reduction sel hYM hMn hM hK hmiddle
  grind

/-! ## Finite controls (positive, falsifier, boundary) -/

-- B(4) = {1,3}, U(4) = {1,2,3} (Escape.md test ledger)
example : selScan true 4 1 = true := by decide
example : selScan true 4 2 = false := by decide
example : selScan true 4 3 = true := by decide
example : selScan false 4 2 = true := by decide
-- falsifier controls at n = 10: offset 5 blocked by anchor, offset 7
-- passes the anchor but shares prime 3 with mark 9 (Escape.md)
example : selScan true 10 5 = false := by decide
example : selScan true 10 7 = false := by decide
example : selScan true 10 3 = true := by decide
-- boundary: strict cutoff a < n, offset 0 never selected
example : selScan true 10 10 = false := by decide
example : selScan false 10 0 = false := by decide
-- shift control: U(11) offsets are 1 and 1 + B(10) offsets {1,3}
example : selScan false 11 1 = true := by decide
example : selScan false 11 2 = true := by decide
example : selScan false 11 4 = true := by decide
example : selScan false 11 3 = false := by decide

end Erdos460EscapeFormal

#print axioms Erdos460EscapeFormal.exists_prime_dvd
#print axioms Erdos460EscapeFormal.scan_greedy
#print axioms Erdos460EscapeFormal.greedy_exists
#print axioms Erdos460EscapeFormal.greedy_unique
#print axioms Erdos460EscapeFormal.rough_forced
#print axioms Erdos460EscapeFormal.offset_one_selected
#print axioms Erdos460EscapeFormal.primorial_blocks
#print axioms Erdos460EscapeFormal.first_escape
#print axioms Erdos460EscapeFormal.primorial_of_no_escape
#print axioms Erdos460EscapeFormal.primorial_prefix_iff
#print axioms Erdos460EscapeFormal.primorial_weight_eq_one
#print axioms Erdos460EscapeFormal.shift_equivalence
#print axioms Erdos460EscapeFormal.shift_weight_diff
#print axioms Erdos460EscapeFormal.unbounded_iff
#print axioms Erdos460EscapeFormal.I_shell_le_one
#print axioms Erdos460EscapeFormal.I_dyadic_le
#print axioms Erdos460EscapeFormal.charged_count_le
#print axioms Erdos460EscapeFormal.middle_band_reduction
#print axioms Erdos460EscapeFormal.primorial_middle_band_reduction
#print axioms Erdos460EscapeFormal.middle_le_total
