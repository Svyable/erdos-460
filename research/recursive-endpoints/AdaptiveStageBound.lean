import Lean
import CoverCounting

namespace Erdos460.AdaptiveStageBound

open Erdos460.CoverCounting

/-!
# Finite stage-coverage bound for adaptive-cutoff short shifts

Formalizes Steps 1 and 2 of `research/recursive-endpoints/ADAPTIVE-COVER.md`
(PR #297) on top of `Erdos460.CoverCounting.covered_count`:

1. `fact_le_prod_distinct_ge_two`: the product of `r` or more distinct natural
   numbers each `≥ 2` is at least `(r + 1)!`.
2. `stage_sources_bound`: for any list `ps` of `j` distinct integers `≥ 2`
   (e.g., the first `j` primes), retention threshold `r`, and shift `H` with
   `2 * H ≤ (r + 1)!`, the candidate sources
       `stageSources ps r H`
   satisfy `length ≤ 2^j`, `2 * H ≤ d` for every `(d, H) ∈ sources`, and the
   `covered_count` sum is bounded by
       `2^j * ((2 * N) / (r + 1)! * (2 * H + 1))`.
3. `stage_covered_count`: consequently any duplicate-free list `ns` of
   endpoints `≤ N` hit by stage `(ps, r, H)` has length at most
       `2^j * ((2 * N) / (r + 1)! * (2 * H + 1))`.
4. `stage_covered_ratio_bound`: clearing the floor and factorial yields the
   exact integer inequality
       `ns.length * (r + 1)! ≤ 2^(j + 1) * N * (2 * H + 1)`.

Note: The asymptotic tail sum over `j → ∞` and density-zero conclusion remain
written in `ADAPTIVE-COVER.md`. This does not resolve Erdős #460(iii).
-/

/-- Factorial in core Lean. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by simp [fact]
  | n + 1 => Nat.mul_pos (Nat.zero_lt_succ n) (fact_pos n)

theorem fact_le_fact : ∀ {a b : Nat}, a ≤ b → fact a ≤ fact b
  | a, b, h => by
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact Nat.le_refl 1
    | succ b ih =>
      by_cases hab : a ≤ b
      · have h1 := ih hab
        have h2 : fact b ≤ (b + 1) * fact b := by
          have := Nat.mul_le_mul_right (fact b) (show 1 ≤ b + 1 by omega)
          simpa using this
        exact Nat.le_trans h1 h2
      · have : a = b + 1 := by omega
        subst this; exact Nat.le_refl _

/-- Rising factorial `a * (a + 1) * ... * (a + r - 1)`. -/
def risingFact : Nat → Nat → Nat
  | _, 0 => 1
  | a, r + 1 => a * risingFact (a + 1) r

theorem risingFact_le_mono : ∀ r a b : Nat, a ≤ b → risingFact a r ≤ risingFact b r
  | 0, _, _, _ => Nat.le_refl 1
  | r + 1, a, b, hab =>
    Nat.mul_le_mul hab (risingFact_le_mono r (a + 1) (b + 1) (by omega))

/-- `risingFact 2 r = fact (r + 1)`. -/
theorem risingFact_two_eq_fact : ∀ r : Nat, risingFact 2 r = fact (r + 1) := by
  have hgen : ∀ r a : Nat, 1 ≤ a → risingFact a r * fact (a - 1) = fact (a + r - 1) := by
    intro r
    induction r with
    | zero =>
      intro a ha
      simp [risingFact]
    | succ r ih =>
      intro a ha
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      have h1 : risingFact (k + 1) (r + 1) * fact k =
          risingFact (k + 2) r * ((k + 1) * fact k) := by
        simp only [risingFact, Nat.mul_assoc, Nat.mul_left_comm]
      change risingFact (k + 1) (r + 1) * fact k = fact (k + 1 + (r + 1) - 1)
      rw [h1]
      change risingFact (k + 2) r * fact (k + 1) = fact (k + 1 + (r + 1) - 1)
      have hih := ih (k + 2) (by omega)
      have hidx1 : k + 2 - 1 = k + 1 := by omega
      have hidx2 : k + 2 + r - 1 = k + 1 + (r + 1) - 1 := by omega
      rw [hidx1, hidx2] at hih
      exact hih
  intro r
  have := hgen r 2 (by omega)
  rw [show 2 + r - 1 = r + 1 by omega] at this
  simpa [fact] using this

/-- Delete the first occurrence of `x` from a list. -/
def eraseFirst (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseFirst x ys

theorem mem_of_mem_eraseFirst {x y : Nat} {xs : List Nat} (hy : y ∈ eraseFirst x xs) :
    y ∈ xs := by
  induction xs with
  | nil => cases hy
  | cons z zs ih =>
    simp only [eraseFirst] at hy
    by_cases hzx : z = x
    · simp only [hzx, ↓reduceIte] at hy
      exact List.mem_cons_of_mem _ hy
    · simp only [hzx, ↓reduceIte, List.mem_cons] at hy
      rcases hy with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hmem)

theorem not_mem_eraseFirst_self {x : Nat} {xs : List Nat} (hnd : xs.Nodup) :
    x ∉ eraseFirst x xs := by
  induction xs with
  | nil => simp [eraseFirst]
  | cons z zs ih =>
    rw [List.nodup_cons] at hnd
    simp only [eraseFirst]
    by_cases hzx : z = x
    · subst hzx
      simp only [↓reduceIte]
      exact hnd.1
    · simp only [hzx, ↓reduceIte, List.mem_cons]
      rintro (rfl | hmem)
      · exact hzx rfl
      · exact ih hnd.2 hmem

theorem eraseFirst_nodup {x : Nat} {xs : List Nat} (hnd : xs.Nodup) :
    (eraseFirst x xs).Nodup := by
  induction xs with
  | nil => simp [eraseFirst]
  | cons z zs ih =>
    rw [List.nodup_cons] at hnd
    simp only [eraseFirst]
    by_cases hzx : z = x
    · simp only [hzx, ↓reduceIte]; exact hnd.2
    · simp only [hzx, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (mem_of_mem_eraseFirst hm), ih hnd.2⟩

theorem length_eraseFirst_of_mem {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    (eraseFirst x xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    simp only [eraseFirst]
    by_cases hzx : z = x
    · simp [hzx]
    · simp only [hzx, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl hzx
      · have := ih hmem; omega

theorem mul_prod_eraseFirst_of_mem {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    x * (eraseFirst x xs).prod = xs.prod := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    simp only [eraseFirst]
    by_cases hzx : z = x
    · simp [hzx]
    · simp only [hzx, ↓reduceIte, List.prod_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl hzx
      · rw [← ih hmem]
        simp only [Nat.mul_left_comm]

/-- Minimum element of a nonempty list of natural numbers. -/
theorem exists_min_of_nonempty {xs : List Nat} (hne : xs ≠ []) :
    ∃ m ∈ xs, ∀ y ∈ xs, m ≤ y := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, List.mem_cons_self .., fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy; exact Nat.le_refl _⟩
    | cons z zs =>
      obtain ⟨m, hm, hle⟩ := ih (by simp)
      by_cases hxm : x ≤ m
      · refine ⟨x, List.mem_cons_self .., ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact Nat.le_refl _
        · exact Nat.le_trans hxm (hle y hmem)
      · refine ⟨m, List.mem_cons_of_mem _ hm, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · omega
        · exact hle y hmem

/-- Product of `r` distinct natural numbers each `≥ a` is at least `risingFact a r`. -/
theorem risingFact_le_prod_distinct :
    ∀ (r : Nat) (xs : List Nat) (a : Nat),
      xs.length = r → xs.Nodup → (∀ x ∈ xs, a ≤ x) → risingFact a r ≤ xs.prod := by
  intro r
  induction r with
  | zero =>
    intro xs a hlen _ _
    cases xs with
    | nil => simp [risingFact]
    | cons _ _ => simp at hlen
  | succ r ih =>
    intro xs a hlen hnd hge
    have hne : xs ≠ [] := by intro h; subst h; simp at hlen
    obtain ⟨m, hm, hmin⟩ := exists_min_of_nonempty hne
    have hlen_y : (eraseFirst m xs).length = r := by
      have := length_eraseFirst_of_mem hm; omega
    have hnd_y : (eraseFirst m xs).Nodup := eraseFirst_nodup hnd
    have hge_y : ∀ y ∈ eraseFirst m xs, m + 1 ≤ y := by
      intro y hy
      have hym : y ∈ xs := mem_of_mem_eraseFirst hy
      have hmy : m ≤ y := hmin y hym
      have hne_ym : y ≠ m := fun heq => not_mem_eraseFirst_self hnd (heq ▸ hy)
      omega
    have hma : a ≤ m := hge m hm
    have hih := ih (eraseFirst m xs) (m + 1) hlen_y hnd_y hge_y
    have hmono := risingFact_le_mono r (a + 1) (m + 1) (by omega)
    have hprod : m * (eraseFirst m xs).prod = xs.prod := mul_prod_eraseFirst_of_mem hm
    simp only [risingFact]
    calc a * risingFact (a + 1) r
        ≤ m * risingFact (m + 1) r := Nat.mul_le_mul hma hmono
      _ ≤ m * (eraseFirst m xs).prod := Nat.mul_le_mul_left m hih
      _ = xs.prod := hprod

/-- Any list of `r` or more distinct natural numbers each `≥ 2` has product `≥ (r + 1)!`. -/
theorem fact_le_prod_distinct_ge_two {xs : List Nat} {r : Nat}
    (hlen : r ≤ xs.length) (hnd : xs.Nodup) (hge2 : ∀ x ∈ xs, 2 ≤ x) :
    fact (r + 1) ≤ xs.prod := by
  have h1 : risingFact 2 xs.length ≤ xs.prod :=
    risingFact_le_prod_distinct xs.length xs 2 rfl hnd hge2
  rw [risingFact_two_eq_fact] at h1
  exact Nat.le_trans (fact_le_fact (by omega)) h1

/-- All sublists of a list (core Lean). -/
def allSublists : List Nat → List (List Nat)
  | [] => [[]]
  | p :: ps =>
    let rest := allSublists ps
    rest ++ rest.map (p :: ·)

theorem length_allSublists (ps : List Nat) : (allSublists ps).length = 2 ^ ps.length := by
  induction ps with
  | nil => simp [allSublists]
  | cons p ps ih =>
    simp [allSublists, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_allSublists_of_sublist {ps qs : List Nat} (hsub : qs.Sublist ps) :
    qs ∈ allSublists ps := by
  induction hsub with
  | slnil => simp [allSublists]
  | cons p _ ih =>
    simp only [allSublists, List.mem_append]
    exact Or.inl ih
  | cons_cons p _ ih =>
    simp only [allSublists, List.mem_append, List.mem_map]
    exact Or.inr ⟨_, ih, rfl⟩

theorem sublist_of_mem_allSublists {ps qs : List Nat} (hmem : qs ∈ allSublists ps) :
    qs.Sublist ps := by
  induction ps generalizing qs with
  | nil =>
    simp only [allSublists, List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact List.Sublist.slnil
  | cons p ps ih =>
    simp only [allSublists, List.mem_append, List.mem_map] at hmem
    rcases hmem with h1 | ⟨ys, hy, rfl⟩
    · exact List.Sublist.cons p (ih h1)
    · exact List.Sublist.cons_cons p (ih hy)

/-- Candidate `(d, H)` source pairs from all sublists of `ps` of length `≥ r`. -/
def stageSources (ps : List Nat) (r H : Nat) : List (Nat × Nat) :=
  ((allSublists ps).filter (fun qs => decide (r ≤ qs.length))).map (fun qs => (qs.prod, H))

theorem length_stageSources_le (ps : List Nat) (r H : Nat) :
    (stageSources ps r H).length ≤ 2 ^ ps.length := by
  unfold stageSources
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (length_allSublists ps))

private theorem sum_le_length_mul {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- Uniform finite stage-source bound (Steps 1–2 of `ADAPTIVE-COVER.md`). -/
theorem stage_sources_bound (ps : List Nat) (r H N : Nat)
    (hnd : ps.Nodup) (hge2 : ∀ p ∈ ps, 2 ≤ p) :
    ((stageSources ps r H).map fun (d, H') => (2 * N) / d * (2 * H' + 1)).sum ≤
      2 ^ ps.length * ((2 * N) / fact (r + 1) * (2 * H + 1)) := by
  have hterm : ∀ s ∈ stageSources ps r H,
      (2 * N) / s.1 * (2 * s.2 + 1) ≤ (2 * N) / fact (r + 1) * (2 * H + 1) := by
    intro s hs
    unfold stageSources at hs
    rw [List.mem_map] at hs
    obtain ⟨qs, hqs_flt, rfl⟩ := hs
    rw [List.mem_filter] at hqs_flt
    have hsub : qs.Sublist ps := sublist_of_mem_allSublists hqs_flt.1
    have hlen : r ≤ qs.length := of_decide_eq_true hqs_flt.2
    have hqs_nd : qs.Nodup := List.Nodup.sublist hsub hnd
    have hqs_ge2 : ∀ q ∈ qs, 2 ≤ q := fun q hq => hge2 q (hsub.subset hq)
    have hfac : fact (r + 1) ≤ qs.prod := fact_le_prod_distinct_ge_two hlen hqs_nd hqs_ge2
    have hdiv : (2 * N) / qs.prod ≤ (2 * N) / fact (r + 1) :=
      Nat.div_le_div_left hfac (fact_pos (r + 1))
    exact Nat.mul_le_mul_right (2 * H + 1) hdiv
  calc ((stageSources ps r H).map fun (d, H') => (2 * N) / d * (2 * H' + 1)).sum
      ≤ (stageSources ps r H).length * ((2 * N) / fact (r + 1) * (2 * H + 1)) :=
        sum_le_length_mul _ _ _ hterm
    _ ≤ 2 ^ ps.length * ((2 * N) / fact (r + 1) * (2 * H + 1)) :=
        Nat.mul_le_mul_right _ (length_stageSources_le ps r H)

/-- Stage coverage count theorem: combining `stage_sources_bound` with
`Erdos460.CoverCounting.covered_count`. -/
theorem stage_covered_count {ps : List Nat} {r H N : Nat} {ns : List Nat}
    (hnd_p : ps.Nodup) (hge2 : ∀ p ∈ ps, 2 ≤ p)
    (hH : 2 * H ≤ fact (r + 1))
    (hnd_n : ns.Nodup)
    (hhit : ∀ n ∈ ns, n ≤ N ∧ ∃ qs : List Nat, qs.Sublist ps ∧ r ≤ qs.length ∧ shiftHits qs.prod H n) :
    ns.length ≤ 2 ^ ps.length * ((2 * N) / fact (r + 1) * (2 * H + 1)) := by
  have hsmall : ∀ d H', (d, H') ∈ stageSources ps r H → 2 * H' ≤ d := by
    intro d H' hm
    unfold stageSources at hm
    rw [List.mem_map] at hm
    obtain ⟨qs, hqs_flt, heq⟩ := hm
    injection heq with hd hH'
    subst hd hH'
    rw [List.mem_filter] at hqs_flt
    have hsub : qs.Sublist ps := sublist_of_mem_allSublists hqs_flt.1
    have hlen : r ≤ qs.length := of_decide_eq_true hqs_flt.2
    have hfac := fact_le_prod_distinct_ge_two hlen (List.Nodup.sublist hsub hnd_p)
      (fun q hq => hge2 q (hsub.subset hq))
    omega
  have hcov : ∀ n ∈ ns, n ≤ N ∧ ∃ d H', (d, H') ∈ stageSources ps r H ∧ 0 < d ∧ shiftHits d H' n := by
    intro n hn
    obtain ⟨hnN, qs, hsub, hlen, hsh⟩ := hhit n hn
    refine ⟨hnN, qs.prod, H, ?_, ?_, hsh⟩
    · unfold stageSources
      rw [List.mem_map]
      refine ⟨qs, ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨mem_allSublists_of_sublist hsub, decide_eq_true hlen⟩
    · have hfac := fact_le_prod_distinct_ge_two hlen (List.Nodup.sublist hsub hnd_p)
        (fun q hq => hge2 q (hsub.subset hq))
      have := fact_pos (r + 1)
      omega
  exact Nat.le_trans (covered_count hsmall hnd_n hcov) (stage_sources_bound ps r H N hnd_p hge2)

/-- Exact integer ratio form (no division/reals):
`ns.length * (r + 1)! ≤ 2^(j + 1) * N * (2 * H + 1)`. -/
theorem stage_covered_ratio_bound {ps : List Nat} {r H N : Nat} {ns : List Nat}
    (hnd_p : ps.Nodup) (hge2 : ∀ p ∈ ps, 2 ≤ p)
    (hH : 2 * H ≤ fact (r + 1))
    (hnd_n : ns.Nodup)
    (hhit : ∀ n ∈ ns, n ≤ N ∧ ∃ qs : List Nat, qs.Sublist ps ∧ r ≤ qs.length ∧ shiftHits qs.prod H n) :
    ns.length * fact (r + 1) ≤ 2 ^ (ps.length + 1) * N * (2 * H + 1) := by
  have hcount := stage_covered_count hnd_p hge2 hH hnd_n hhit
  have hmul := Nat.mul_le_mul_right (fact (r + 1)) hcount
  have hdiv : ((2 * N) / fact (r + 1)) * fact (r + 1) ≤ 2 * N :=
    Nat.div_mul_le_self (2 * N) (fact (r + 1))
  have hrhs1 :
      2 ^ ps.length * ((2 * N) / fact (r + 1) * (2 * H + 1)) * fact (r + 1) =
        2 ^ ps.length * (((2 * N) / fact (r + 1)) * fact (r + 1)) * (2 * H + 1) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  have hrhs2 : 2 ^ ps.length * (2 * N) * (2 * H + 1) = 2 ^ (ps.length + 1) * N * (2 * H + 1) := by
    rw [Nat.pow_succ]
    simp only [Nat.mul_assoc]
  calc ns.length * fact (r + 1)
      ≤ 2 ^ ps.length * ((2 * N) / fact (r + 1) * (2 * H + 1)) * fact (r + 1) := hmul
    _ = 2 ^ ps.length * (((2 * N) / fact (r + 1)) * fact (r + 1)) * (2 * H + 1) := hrhs1
    _ ≤ 2 ^ ps.length * (2 * N) * (2 * H + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdiv)
    _ = 2 ^ (ps.length + 1) * N * (2 * H + 1) := hrhs2

end Erdos460.AdaptiveStageBound

#print axioms Erdos460.AdaptiveStageBound.fact_le_prod_distinct_ge_two
#print axioms Erdos460.AdaptiveStageBound.stage_sources_bound
#print axioms Erdos460.AdaptiveStageBound.stage_covered_count
#print axioms Erdos460.AdaptiveStageBound.stage_covered_ratio_bound
