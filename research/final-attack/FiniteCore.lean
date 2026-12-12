/-
Erdős 460 — finite greedy core (standalone, Lean core only, no Mathlib).

Spec pinned: offset 0 is selected unconditionally; scanning a = 1, 2, …
offset a is selected iff gcd (n - a) (n - b) = 1 for every previously
selected offset b (including b = 0).

Design: the greedy process is defined once for an arbitrary value
function `v : Nat → Nat`; the Erdős 460 process is the instance
`v a = n - a`.  The single reusable finite lemma is
`greedy_realization_iff`: a predicate `S` agrees with the greedy prefix
up to `N` iff (i) `S 0`, (ii) selected values are pairwise coprime, and
(iii) every non-selected `a ∈ [1, N]` is blocked by an earlier selected
`b < a` with gcd ≠ 1.  Corollaries: pairwise coprimality, mandatory
acceptance iff gcd against the product of selected values is 1,
rejected-witness (the gcd itself is > 1 and divides the offset
difference `a - b`, no prime existence needed), and prefix determined
by residues `n % d` for `1 ≤ d ≤ N`.

Scope: finite prefixes only.  Nothing here asserts divergence,
density, or any asymptotic statement about Erdős 460.
-/

namespace Erdos460FiniteCore

/-- Greedy selected indices up to `N` (inclusive), newest first.
Index 0 is selected unconditionally; index `N+1` is selected iff its
value is coprime to the value of every previously selected index. -/
def greedy (v : Nat → Nat) : Nat → List Nat
  | 0 => [0]
  | N + 1 =>
      if (greedy v N).all (fun b => Nat.gcd (v (N + 1)) (v b) == 1) then
        (N + 1) :: greedy v N
      else
        greedy v N

/-- The Erdős 460 offset process for `n`: selected offsets up to `N`. -/
def selectedOffsets (n N : Nat) : List Nat :=
  greedy (fun a => n - a) N

theorem mem_greedy_succ_iff {v : Nat → Nat} {N a : Nat} :
    a ∈ greedy v (N + 1) ↔
      a ∈ greedy v N ∨
        (a = N + 1 ∧ ∀ b ∈ greedy v N, Nat.gcd (v (N + 1)) (v b) = 1) := by
  by_cases h : (greedy v N).all (fun b => Nat.gcd (v (N + 1)) (v b) == 1) = true
  · have hall : ∀ b ∈ greedy v N, Nat.gcd (v (N + 1)) (v b) = 1 := by
      intro b hb
      have hb' := (List.all_eq_true.mp h) b hb
      simpa using hb'
    simp only [greedy, h, ite_true, List.mem_cons]
    constructor
    · rintro (rfl | ha)
      · exact Or.inr ⟨rfl, hall⟩
      · exact Or.inl ha
    · rintro (ha | ⟨rfl, -⟩)
      · exact Or.inr ha
      · exact Or.inl rfl
  · have hnot : ¬ ∀ b ∈ greedy v N, Nat.gcd (v (N + 1)) (v b) = 1 := by
      intro hall
      apply h
      rw [List.all_eq_true]
      intro b hb
      simp [hall b hb]
    simp only [greedy, h]
    constructor
    · intro ha
      exact Or.inl ha
    · rintro (ha | ⟨-, hall⟩)
      · exact ha
      · exact absurd hall hnot

theorem mem_greedy_le {v : Nat → Nat} : ∀ {N a : Nat}, a ∈ greedy v N → a ≤ N := by
  intro N
  induction N with
  | zero =>
      intro a ha
      simp [greedy] at ha
      omega
  | succ N ih =>
      intro a ha
      rw [mem_greedy_succ_iff] at ha
      rcases ha with ha | ⟨rfl, -⟩
      · have := ih ha
        omega
      · exact Nat.le_refl _

theorem zero_mem_greedy {v : Nat → Nat} : ∀ {N : Nat}, 0 ∈ greedy v N := by
  intro N
  induction N with
  | zero => simp [greedy]
  | succ N ih =>
      rw [mem_greedy_succ_iff]
      exact Or.inl ih

theorem mem_greedy_mono {v : Nat → Nat} {N M a : Nat}
    (hNM : N ≤ M) (ha : a ∈ greedy v N) : a ∈ greedy v M := by
  obtain ⟨k, rfl⟩ : ∃ k, M = N + k := ⟨M - N, by omega⟩
  induction k with
  | zero => simpa using ha
  | succ k ih =>
      have e : N + (k + 1) = (N + k) + 1 := by omega
      rw [e, mem_greedy_succ_iff]
      exact Or.inl (ih (by omega))

/-- Selected values are pairwise coprime. -/
theorem pairwise_coprime_of_mem_greedy {v : Nat → Nat} :
    ∀ {N a b : Nat}, a ∈ greedy v N → b ∈ greedy v N → a ≠ b →
      Nat.gcd (v a) (v b) = 1 := by
  intro N
  induction N with
  | zero =>
      intro a b ha hb hne
      simp [greedy] at ha hb
      exact absurd (ha.trans hb.symm) hne
  | succ N ih =>
      intro a b ha hb hne
      rw [mem_greedy_succ_iff] at ha hb
      rcases ha with ha | ⟨rfl, hall⟩ <;> rcases hb with hb | ⟨rfl, hall'⟩
      · exact ih ha hb hne
      · rw [Nat.gcd_comm]
        exact hall' a ha
      · exact hall b hb
      · exact absurd rfl hne

/-- Step characterization: `N+1` is accepted iff it is coprime to every
previously selected value. -/
theorem accepted_iff {v : Nat → Nat} {N : Nat} :
    N + 1 ∈ greedy v (N + 1) ↔
      ∀ b ∈ greedy v N, Nat.gcd (v (N + 1)) (v b) = 1 := by
  rw [mem_greedy_succ_iff]
  constructor
  · rintro (h | ⟨-, h⟩)
    · have := mem_greedy_le h
      omega
    · exact h
  · intro h
    exact Or.inr ⟨rfl, h⟩

/-- Rejection always has an earlier selected witness with gcd ≠ 1. -/
theorem rejected_witness {v : Nat → Nat} {N : Nat}
    (h : N + 1 ∉ greedy v (N + 1)) :
    ∃ b ∈ greedy v N, Nat.gcd (v (N + 1)) (v b) ≠ 1 := by
  by_cases hcon : ∃ b ∈ greedy v N, Nat.gcd (v (N + 1)) (v b) ≠ 1
  · exact hcon
  · exfalso
    apply h
    rw [accepted_iff]
    intro b hb
    by_cases hg : Nat.gcd (v (N + 1)) (v b) = 1
    · exact hg
    · exact absurd ⟨b, hb, hg⟩ hcon

/-- Coprimality to a list of values is coprimality to their product. -/
theorem coprime_prod_iff {v : Nat → Nat} {x : Nat} {l : List Nat} :
    (∀ b ∈ l, Nat.Coprime x (v b)) ↔ Nat.Coprime x (l.map v).prod := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil]
      constructor
      · intro _
        exact Nat.coprime_one_right x
      · intro _ b hb
        simp at hb
  | cons b l ih =>
      simp only [List.map_cons, List.prod_cons, List.mem_cons]
      constructor
      · intro h
        exact Nat.Coprime.mul_right (h b (Or.inl rfl))
          (ih.mp (fun c hc => h c (Or.inr hc)))
      · intro h c hc
        rcases hc with rfl | hc
        · exact Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_right _ _) h
        · have hprod : Nat.Coprime x (l.map v).prod :=
            Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left _ _) h
          exact ih.mpr hprod c hc

/-- Mandatory acceptance, product form: `N+1` is accepted iff
`gcd (v (N+1)) (product of previously selected values) = 1`. -/
theorem acceptance_iff_gcd_prod {v : Nat → Nat} {N : Nat} :
    N + 1 ∈ greedy v (N + 1) ↔
      Nat.gcd (v (N + 1)) ((greedy v N).map v).prod = 1 := by
  rw [accepted_iff]
  exact coprime_prod_iff

theorem mandatory_acceptance_of_gcd_prod {v : Nat → Nat} {N : Nat}
    (h : Nat.gcd (v (N + 1)) ((greedy v N).map v).prod = 1) :
    N + 1 ∈ greedy v (N + 1) :=
  acceptance_iff_gcd_prod.mpr h

/-- Backward half of the realization characterization, by induction on
the prefix length. -/
theorem greedy_eq_of_realization {v : Nat → Nat} {S : Nat → Prop} (h0 : S 0) :
    ∀ {N : Nat},
      (∀ a b, a ≤ N → b ≤ N → a ≠ b → S a → S b → Nat.gcd (v a) (v b) = 1) →
      (∀ a, 1 ≤ a → a ≤ N → ¬ S a →
        ∃ b, b < a ∧ S b ∧ Nat.gcd (v a) (v b) ≠ 1) →
      ∀ a, a ≤ N → (a ∈ greedy v N ↔ S a) := by
  intro N
  induction N with
  | zero =>
      intro _ _ a ha
      have : a = 0 := by omega
      subst this
      exact ⟨fun _ => h0, fun _ => zero_mem_greedy⟩
  | succ N ih =>
      intro hpair hblock a ha
      have ih' := ih
        (fun a b ha hb hne hSa hSb =>
          hpair a b (by omega) (by omega) hne hSa hSb)
        (fun a h1 ha hSa => hblock a h1 (by omega) hSa)
      by_cases haN : a ≤ N
      · rw [mem_greedy_succ_iff]
        constructor
        · rintro (h | ⟨rfl, -⟩)
          · exact (ih' a haN).mp h
          · omega
        · intro hS
          exact Or.inl ((ih' a haN).mpr hS)
      · have haeq : a = N + 1 := by omega
        subst haeq
        rw [accepted_iff]
        constructor
        · intro hall
          by_cases hS : S (N + 1)
          · exact hS
          · obtain ⟨b, hb_lt, hSb, hgcd⟩ :=
              hblock (N + 1) (by omega) (Nat.le_refl _) hS
            exact absurd (hall b ((ih' b (by omega)).mpr hSb)) hgcd
        · intro hS b hb
          have hb_le := mem_greedy_le hb
          exact hpair (N + 1) b (Nat.le_refl _) (by omega) (by omega) hS
            ((ih' b hb_le).mp hb)

/-- **Main finite lemma (realization iff).**  A predicate `S` agrees with
the greedy prefix up to `N` iff `S 0`, selected values are pairwise
coprime, and every non-selected `a ∈ [1, N]` is blocked by an earlier
selected `b < a` with `gcd (v a) (v b) ≠ 1`.  This captures the greedy
order exactly: no prime-ownership, spacing, or product hypothesis is
needed, and each of those is a corollary or a reformulation. -/
theorem greedy_realization_iff {v : Nat → Nat} {N : Nat} {S : Nat → Prop} :
    (∀ a, a ≤ N → (a ∈ greedy v N ↔ S a)) ↔
      S 0 ∧
        (∀ a b, a ≤ N → b ≤ N → a ≠ b → S a → S b →
          Nat.gcd (v a) (v b) = 1) ∧
        (∀ a, 1 ≤ a → a ≤ N → ¬ S a →
          ∃ b, b < a ∧ S b ∧ Nat.gcd (v a) (v b) ≠ 1) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact (h 0 (Nat.zero_le N)).mp zero_mem_greedy
    · intro a b ha hb hne hSa hSb
      exact pairwise_coprime_of_mem_greedy ((h a ha).mpr hSa)
        ((h b hb).mpr hSb) hne
    · intro a ha1 haN hSa
      obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
      have hnot : k + 1 ∉ greedy v (k + 1) := by
        intro hmem
        exact hSa ((h (k + 1) haN).mp (mem_greedy_mono haN hmem))
      obtain ⟨b, hb, hgcd⟩ := rejected_witness hnot
      have hb_le : b ≤ k := mem_greedy_le hb
      exact ⟨b, by omega,
        (h b (by omega)).mp (mem_greedy_mono (by omega : k ≤ N) hb), hgcd⟩
  · rintro ⟨h0, hpair, hblock⟩
    exact greedy_eq_of_realization h0 hpair hblock

/-- The greedy prefix is determined by the coprimality pattern alone. -/
theorem greedy_eq_of_gcd_pattern_eq {v w : Nat → Nat} :
    ∀ {N : Nat},
      (∀ a b, b < a → a ≤ N →
        (Nat.gcd (v a) (v b) = 1 ↔ Nat.gcd (w a) (w b) = 1)) →
      greedy v N = greedy w N := by
  intro N
  induction N with
  | zero => intro _; rfl
  | succ N ih =>
      intro h
      have ih' : greedy v N = greedy w N :=
        ih (fun a b hb ha => h a b hb (by omega))
      by_cases h1 :
          (greedy w N).all (fun b => Nat.gcd (v (N + 1)) (v b) == 1) = true
      · have h2 :
            (greedy w N).all (fun b => Nat.gcd (w (N + 1)) (w b) == 1) = true := by
          rw [List.all_eq_true] at h1 ⊢
          intro b hb
          have hb_le := mem_greedy_le hb
          have hg : Nat.gcd (v (N + 1)) (v b) = 1 := by
            simpa using h1 b hb
          have hg' := (h (N + 1) b (by omega) (Nat.le_refl _)).mp hg
          simp [hg']
        simp [greedy, ih', h1, h2]
      · have h2 :
            ¬ (greedy w N).all (fun b => Nat.gcd (w (N + 1)) (w b) == 1) = true := by
          intro h2
          apply h1
          rw [List.all_eq_true] at h2 ⊢
          intro b hb
          have hb_le := mem_greedy_le hb
          have hg : Nat.gcd (w (N + 1)) (w b) = 1 := by
            simpa using h2 b hb
          have hg' := (h (N + 1) b (by omega) (Nat.le_refl _)).mpr hg
          simp [hg']
        simp [greedy, ih', h1, h2]

/-! ### Specialization to `v a = n - a` -/

theorem gcd_add_self_right' (x d : Nat) :
    Nat.gcd x (x + d) = Nat.gcd x d := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd_iff.mpr
    refine ⟨Nat.gcd_dvd_left x (x + d), ?_⟩
    have h := Nat.dvd_sub (Nat.gcd_dvd_right x (x + d))
      (Nat.gcd_dvd_left x (x + d))
    simpa using h
  · apply Nat.dvd_gcd_iff.mpr
    exact ⟨Nat.gcd_dvd_left x d,
      Nat.dvd_add (Nat.gcd_dvd_left x d) (Nat.gcd_dvd_right x d)⟩

/-- For `b < a < n`: `gcd (n - a) (n - b) = gcd (n - a) (a - b)`.
Only the offset difference matters. -/
theorem gcd_offset_eq_gcd_diff {n a b : Nat} (hb : b < a) (ha : a < n) :
    Nat.gcd (n - a) (n - b) = Nat.gcd (n - a) (a - b) := by
  have e : n - b = (n - a) + (a - b) := by omega
  rw [e]
  exact gcd_add_self_right' (n - a) (a - b)

/-- Rejected offset witness, offset form: some earlier selected `b`
has `gcd (n - a) (n - b) > 1`, and that gcd divides the difference
`a - b`.  (Any prime divisor of the gcd is then a prime witness
dividing both values and the difference; prime existence is not
needed for the finite core.) -/
theorem rejected_offset_witness {n a : Nat} (ha1 : 1 ≤ a) (han : a < n)
    (hnot : a ∉ selectedOffsets n a) :
    ∃ b, b < a ∧ b ∈ selectedOffsets n (a - 1) ∧
      1 < Nat.gcd (n - a) (n - b) ∧ Nat.gcd (n - a) (n - b) ∣ a - b := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hnot' : k + 1 ∉ greedy (fun a => n - a) (k + 1) := hnot
  obtain ⟨b, hb, hgcd⟩ := rejected_witness hnot'
  change Nat.gcd (n - (k + 1)) (n - b) ≠ 1 at hgcd
  have hb_le : b ≤ k := mem_greedy_le hb
  refine ⟨b, by omega, ?_, ?_, ?_⟩
  · have e : k + 1 - 1 = k := by omega
    rw [e]
    exact hb
  · have hdvd := Nat.gcd_dvd_left (n - (k + 1)) (n - b)
    obtain ⟨c, hc⟩ := hdvd
    have hpos : 0 < Nat.gcd (n - (k + 1)) (n - b) := by
      by_cases hz : 0 < Nat.gcd (n - (k + 1)) (n - b)
      · exact hz
      · exfalso
        have hz' : Nat.gcd (n - (k + 1)) (n - b) = 0 := by omega
        rw [hz'] at hc
        simp at hc
        omega
    omega
  · rw [gcd_offset_eq_gcd_diff (by omega : b < k + 1) han]
    exact Nat.gcd_dvd_right _ _

theorem dvd_sub_of_mod_eq {d n n' : Nat} (h : n % d = n' % d)
    (hle : n ≤ n') : d ∣ n' - n := by
  refine ⟨n' / d - n / d, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have e1 := Nat.div_add_mod n d
  have e2 := Nat.div_add_mod n' d
  omega

theorem sub_mod_eq_of_mod_eq {d n n' a : Nat} (ha : a < n) (ha' : a < n')
    (h : n % d = n' % d) : (n - a) % d = (n' - a) % d := by
  rcases Nat.le_total n n' with hle | hle
  · obtain ⟨k, hk⟩ := dvd_sub_of_mod_eq h hle
    have e : n' - a = (n - a) + d * k := by omega
    rw [e, Nat.add_mul_mod_self_left]
  · obtain ⟨k, hk⟩ := dvd_sub_of_mod_eq h.symm hle
    have e : n - a = (n' - a) + d * k := by omega
    rw [e, Nat.add_mul_mod_self_left]

/-- The pairwise gcd at offsets `b < a` depends only on `n % (a - b)`. -/
theorem gcd_offset_eq_of_residue {n n' a b : Nat} (hb : b < a)
    (ha : a < n) (ha' : a < n') (h : n % (a - b) = n' % (a - b)) :
    Nat.gcd (n - a) (n - b) = Nat.gcd (n' - a) (n' - b) := by
  rw [gcd_offset_eq_gcd_diff hb ha, gcd_offset_eq_gcd_diff hb ha']
  have e1 : Nat.gcd (n - a) (a - b) = Nat.gcd ((n - a) % (a - b)) (a - b) := by
    rw [Nat.gcd_comm (n - a) (a - b), Nat.gcd_rec (a - b) (n - a)]
  have e2 : Nat.gcd (n' - a) (a - b) = Nat.gcd ((n' - a) % (a - b)) (a - b) := by
    rw [Nat.gcd_comm (n' - a) (a - b), Nat.gcd_rec (a - b) (n' - a)]
  rw [e1, e2, sub_mod_eq_of_mod_eq ha ha' h]

/-- **Prefix determined by residues:** if `N < n`, `N < n'`, and
`n % d = n' % d` for every `1 ≤ d ≤ N`, the selected offsets up to `N`
coincide. -/
theorem selectedOffsets_eq_of_residues {n n' N : Nat}
    (hN : N < n) (hN' : N < n')
    (hres : ∀ d, 1 ≤ d → d ≤ N → n % d = n' % d) :
    selectedOffsets n N = selectedOffsets n' N := by
  show greedy (fun a => n - a) N = greedy (fun a => n' - a) N
  apply greedy_eq_of_gcd_pattern_eq
  intro a b hb ha
  have hmod : n % (a - b) = n' % (a - b) := hres (a - b) (by omega) (by omega)
  have heq := gcd_offset_eq_of_residue hb (by omega) (by omega) hmod
  change (Nat.gcd (n - a) (n - b) = 1 ↔ Nat.gcd (n' - a) (n' - b) = 1)
  rw [heq]

/-- Realization iff, offset form (the `v a = n - a` instance). -/
theorem selectedOffsets_realization_iff {n N : Nat} {S : Nat → Prop} :
    (∀ a, a ≤ N → (a ∈ selectedOffsets n N ↔ S a)) ↔
      S 0 ∧
        (∀ a b, a ≤ N → b ≤ N → a ≠ b → S a → S b →
          Nat.gcd (n - a) (n - b) = 1) ∧
        (∀ a, 1 ≤ a → a ≤ N → ¬ S a →
          ∃ b, b < a ∧ S b ∧ Nat.gcd (n - a) (n - b) ≠ 1) :=
  greedy_realization_iff

/-! ### Controls (positive, falsifier, boundary) -/

-- Positive: full scan for n = 30 (values 30, 29, 23, 19, 17, 13, 11, 7, 1).
example : selectedOffsets 30 29 = [29, 23, 19, 17, 13, 11, 7, 1, 0] := by decide
-- Positive: full scan for n = 12 (values 12, 11, 7, 5, 1).
example : selectedOffsets 12 11 = [11, 7, 5, 1, 0] := by decide
-- Falsifier: offset 6 for n = 12 has value 6, gcd (6, 12) = 6, blocked by 0.
example : 6 ∉ selectedOffsets 12 11 := by decide
-- Falsifier: offset 2 for n = 12 has value 10, gcd (10, 12) = 2.
example : 2 ∉ selectedOffsets 12 11 := by decide
-- Boundary: prefix of length 0 is exactly offset 0, for any n.
example (n : Nat) : selectedOffsets n 0 = [0] := rfl
-- Mandatory-acceptance instance: at a = 5, n = 12, selected values so
-- far are 11 and 12; gcd (7, 11 * 12) = 1 forces acceptance of 5.
example :
    Nat.gcd (12 - 5) (((selectedOffsets 12 4).map (fun a => 12 - a)).prod) = 1 := by
  decide
example : 5 ∈ selectedOffsets 12 5 := by decide
-- Residue control: 30 and 90 agree mod d for 1 ≤ d ≤ 5, prefixes agree.
example : selectedOffsets 30 5 = selectedOffsets 90 5 := by decide
example : selectedOffsets 30 5 = [1, 0] := by decide

#print axioms greedy_realization_iff
#print axioms selectedOffsets_realization_iff
#print axioms acceptance_iff_gcd_prod
#print axioms rejected_offset_witness
#print axioms selectedOffsets_eq_of_residues
#print axioms pairwise_coprime_of_mem_greedy

end Erdos460FiniteCore
