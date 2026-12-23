/-
Lemma L for Erdős 460: pricing late blockers across dyadic shells and
bounding single-rail accumulation in the height-filtered causal incidence
complex. Core-only Lean 4.36; imports the elementary capacity/separation
module and adds no Mathlib dependency.

A rail `p` is the residue class `p ∣ n - a`. Separation forces consecutive
hits on that rail to differ by a multiple of `p`. Inside one dyadic shell
`k = Nat.log2 a` the diameter is `2^k - 1`, so the hit count is at most
`(2^k - 1) / p + 1`, and at most one hit occurs once `p ≥ 2^k`. The
late/rough height filter `a < p` is stronger: two late hits would differ
by a positive multiple of `p` still strictly less than `p`, so each rail
carries at most one late rung, globally.

Unfiltered small-prime rails do accumulate: rail `2` at endpoint `17`
already has scaled harmonic mass strictly above `2`. Dropping the
threshold `p ≥ 2^k` is sharp at `p = 2^k - 1`. Dropping primality lets
modulus `1` fill a shell. Those controls are load-bearing.

Exact label: elementary mechanism theorems plus a named remaining wall.
Single-rail late uniqueness does not collapse multi-rail incidences onto
a uniform global late-offset price, and it does not compare that price
with forced weight at the same endpoint. Erdős 460 (i)/(iii) remain open.
-/

import CausalIncidenceComplex

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.CausalIncidenceComplex

/-! ## Rail lists, late hits, and Nat-scaled charges -/

/-- Offset `a` lies on rail `p` at endpoint `n`. -/
def OnRail (n a p : Nat) : Prop :=
  a < n ∧ p ∣ n - a

/-- Late/rough height on a rail: the rail strictly exceeds the offset. -/
def LateOnRail (n a p : Nat) : Prop :=
  OnRail n a p ∧ a < p

/-- All offsets on rail `p` below endpoint `n`, in increasing order. -/
def railHits (n p : Nat) : List Nat :=
  (List.range n).filter fun a => decide (p ∣ n - a)

/-- Rail hits whose dyadic shell is exactly `k`. -/
def shellHits (n p k : Nat) : List Nat :=
  (railHits n p).filter fun a => shell a == k

/-- Late hits on rail `p`: rail hits with `a < p`. -/
def lateHits (n p : Nat) : List Nat :=
  (railHits n p).filter fun a => decide (a < p)

/-- Shell-scaled reciprocal charge: offset `0` contributes `0`, otherwise
`2^k / a`. In shell `k ≥ 1` one has `2^k ≤ a`, so each positive hit
contributes at most `1`. -/
def scaledCharge (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => (if a = 0 then 0 else (2 ^ k) / a) + scaledCharge k rest

/-- Unscaled reciprocal numerators against a common multiple `L`: each
positive offset `a` contributes `L / a`. -/
def scaledHarm (L : Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => (if a = 0 then 0 else L / a) + scaledHarm L rest

/-! ## List helpers -/

theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
      have hnd := List.nodup_cons.mp h
      rw [List.filter_cons]
      split
      · refine List.nodup_cons.mpr ⟨?_, nodup_filter p hnd.2⟩
        intro hx
        exact hnd.1 (List.mem_filter.mp hx).1
      · exact nodup_filter p hnd.2

theorem railHits_nodup (n p : Nat) : (railHits n p).Nodup :=
  nodup_filter _ List.nodup_range

theorem shellHits_nodup (n p k : Nat) : (shellHits n p k).Nodup :=
  nodup_filter _ (railHits_nodup n p)

theorem lateHits_nodup (n p : Nat) : (lateHits n p).Nodup :=
  nodup_filter _ (railHits_nodup n p)

theorem mem_railHits {n p a : Nat} :
    a ∈ railHits n p ↔ a < n ∧ p ∣ n - a := by
  simp [railHits, List.mem_filter, List.mem_range, decide_eq_true_eq]

theorem mem_shellHits {n p k a : Nat} :
    a ∈ shellHits n p k ↔ a ∈ railHits n p ∧ shell a = k := by
  simp [shellHits, List.mem_filter, beq_iff_eq]

theorem mem_lateHits {n p a : Nat} :
    a ∈ lateHits n p ↔ a ∈ railHits n p ∧ a < p := by
  simp [lateHits, List.mem_filter, decide_eq_true_eq]

theorem length_filter_ne_add (N : Nat) :
    ∀ xs : List Nat, xs.Nodup →
      xs.length =
        (xs.filter fun y => y != N).length + (if N ∈ xs then 1 else 0)
  | [], _ => by simp
  | x :: xs, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      have ih := length_filter_ne_add N xs hnd'.2
      rw [List.filter_cons, List.length_cons]
      by_cases hx : x = N
      · subst hx
        have hnot : x ∉ xs := hnd'.1
        have hfilt : (xs.filter fun y => y != x) = xs := by
          apply List.filter_eq_self.mpr
          intro y hy
          exact bne_iff_ne.mpr (fun he => hnot (he ▸ hy))
        rw [show (x != x) = false from bne_self_eq_false x]
        simp only [Bool.false_eq_true, ↓reduceIte, hfilt]
        have hxmem : x ∈ x :: xs := List.mem_cons_self
        simp [hxmem, ih]
      · have hxB : (x != N) = true := bne_iff_ne.mpr hx
        rw [hxB]
        simp only [↓reduceIte, List.length_cons]
        by_cases hmem : N ∈ xs
        · have : N ∈ x :: xs := List.mem_cons_of_mem x hmem
          simp [hmem, this, ih]
        · have : N ∉ x :: xs := by
            intro h
            cases List.mem_cons.mp h with
            | inl he => exact hx he.symm
            | inr hm => exact hmem hm
          simp [hmem, this, ih]

theorem length_le_of_nodup_lt :
    ∀ (N : Nat) (xs : List Nat),
      xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N
  | 0, xs, _, hlt => by
      match xs with
      | [] => exact Nat.zero_le _
      | x :: _ => exact (Nat.not_lt_zero x (hlt x (by simp))).elim
  | N + 1, xs, hnd, hlt => by
      have hfilt : ∀ y ∈ xs.filter (fun y => y != N), y < N := by
        intro y hy
        have hyxs := (List.mem_filter.mp hy).1
        have hyN : y < N + 1 := hlt y hyxs
        have : y ≠ N := bne_iff_ne.mp (List.mem_filter.mp hy).2
        omega
      have hndF : (xs.filter fun y => y != N).Nodup := nodup_filter _ hnd
      have hlenF := length_le_of_nodup_lt N _ hndF hfilt
      have hsplit := length_filter_ne_add N xs hnd
      by_cases hN : N ∈ xs
      · simp [hN] at hsplit
        omega
      · simp [hN] at hsplit
        omega

theorem map_bucket_nodup {lo p : Nat} {xs : List Nat}
    (hnd : xs.Nodup)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, (a - lo) / p = (b - lo) / p → a = b) :
    (xs.map fun a => (a - lo) / p).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
      have hnd' := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, ih hnd'.2 ?_⟩
      · intro hx
        obtain ⟨y, hy, heq⟩ := List.mem_map.mp hx
        have : x = y := hinj x (by simp) y (List.mem_cons_of_mem x hy) heq.symm
        exact hnd'.1 (this ▸ hy)
      · intro a ha b hb heq
        exact hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) heq

/-! ## Separation, shells, and diameter -/

/-- Single-rail form of `separation`: two hits on rail `p` force `p ∣ b - a`. -/
theorem rail_spacing {n a b p : Nat}
    (ha : OnRail n a p) (hb : OnRail n b p) (hab : a ≤ b) :
    p ∣ b - a := by
  have h1 := ha.2
  have h2 := hb.2
  have hh := Nat.dvd_sub h1 h2
  have hbn := hb.1
  rwa [show (n - a) - (n - b) = b - a by omega] at hh

theorem rail_spacing_of_mem {n a b p : Nat}
    (ha : a ∈ railHits n p) (hb : b ∈ railHits n p) (hab : a ≤ b) :
    p ∣ b - a :=
  rail_spacing (mem_railHits.mp ha) (mem_railHits.mp hb) hab

theorem shell_eq_zero {a : Nat} : shell a = 0 ↔ a ≤ 1 := by
  unfold shell
  constructor
  · intro h
    by_cases ha : a = 0
    · omega
    · have := (Nat.log2_eq_iff ha).mp h
      have : a < 2 := by simpa using this.2
      omega
  · intro h
    match a with
    | 0 => exact Nat.log2_zero
    | 1 => decide
    | _ + 2 => omega

theorem shell_bounds {a k : Nat} (ha : a ≠ 0) :
    shell a = k ↔ 2 ^ k ≤ a ∧ a < 2 ^ (k + 1) := by
  unfold shell
  exact Nat.log2_eq_iff ha

theorem two_pow_shell_le {a : Nat} (ha : a ≠ 0) : 2 ^ shell a ≤ a :=
  Nat.log2_self_le ha

theorem shell_lt_two_pow_succ (a : Nat) : a < 2 ^ (shell a + 1) := by
  by_cases ha : a = 0
  · subst ha
    simp [shell, Nat.log2_zero]
  · exact ((Nat.log2_eq_iff ha).mp rfl).2

/-- Distinct offsets in one positive shell differ by at most `2^k - 1`. -/
theorem shell_diam {a b k : Nat}
    (ha : shell a = k) (hb : shell b = k) (hk : 1 ≤ k) (hab : a ≤ b) :
    b - a < 2 ^ k := by
  have ha0 : a ≠ 0 := by
    intro h
    subst h
    have : shell 0 = 0 := by simp [shell, Nat.log2_zero]
    omega
  have hb0 : b ≠ 0 := by
    intro h
    subst h
    have : a = 0 := by omega
    exact ha0 this
  have haB := (shell_bounds ha0).mp ha
  have hbB := (shell_bounds hb0).mp hb
  have : b < a + 2 ^ k := by
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two]
    omega
  omega

theorem shell_lo_hi {a k : Nat} (ha : shell a = k) (hk : 1 ≤ k) :
    2 ^ k ≤ a ∧ a < 2 ^ (k + 1) := by
  have ha0 : a ≠ 0 := by
    intro h
    subst h
    have : shell 0 = 0 := by simp [shell, Nat.log2_zero]
    omega
  exact (shell_bounds ha0).mp ha

/-! ## Counting bound for a spaced list in an interval -/

theorem bucket_strict_mono {lo p a b : Nat}
    (hp : 0 < p) (hloa : lo ≤ a) (hab : a < b) (hgap : p ≤ b - a) :
    (a - lo) / p + 1 ≤ (b - lo) / p := by
  have hle : a - lo + p ≤ b - lo := by omega
  have hdiv : (a - lo + p) / p ≤ (b - lo) / p := Nat.div_le_div_right hle
  have : (a - lo + p) / p = (a - lo) / p + 1 := Nat.add_div_right (a - lo) hp
  omega

theorem bucket_lt_of_mem {lo hi p a : Nat}
    (_hp : 0 < p) (_hlo : lo ≤ a) (hhi : a ≤ hi) :
    (a - lo) / p < (hi - lo) / p + 1 := by
  have : a - lo ≤ hi - lo := Nat.sub_le_sub_right hhi lo
  have : (a - lo) / p ≤ (hi - lo) / p := Nat.div_le_div_right this
  exact Nat.lt_succ_of_le this

/-- A nodup list of offsets in `[lo, hi]` whose distinct members differ by
at least `p ≥ 1` has length at most `(hi - lo) / p + 1`. -/
theorem length_le_of_spaced {xs : List Nat} {lo hi p : Nat}
    (hp : 0 < p) (hnd : xs.Nodup)
    (hlo : ∀ a ∈ xs, lo ≤ a) (hhi : ∀ a ∈ xs, a ≤ hi)
    (hgap : ∀ a ∈ xs, ∀ b ∈ xs, a < b → p ≤ b - a) :
    xs.length ≤ (hi - lo) / p + 1 := by
  let f := fun a => (a - lo) / p
  have hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b := by
    intro a ha b hb heq
    by_cases hab : a = b
    · exact hab
    · have hlt : a < b ∨ b < a := Nat.lt_or_gt_of_ne hab
      cases hlt with
      | inl h =>
          have := bucket_strict_mono hp (hlo a ha) h (hgap a ha b hb h)
          have : f a + 1 ≤ f b := this
          omega
      | inr h =>
          have := bucket_strict_mono hp (hlo b hb) h (hgap b hb a ha h)
          have : f b + 1 ≤ f a := this
          omega
  have hndF : (xs.map f).Nodup := map_bucket_nodup hnd hinj
  have hlt : ∀ y ∈ xs.map f, y < (hi - lo) / p + 1 := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact bucket_lt_of_mem hp (hlo a ha) (hhi a ha)
  have hlen : (xs.map f).length ≤ (hi - lo) / p + 1 :=
    length_le_of_nodup_lt _ _ hndF hlt
  simpa [List.length_map] using hlen

/-! ## Shell-wise single-rail counting -/

theorem rail_gap_of_prime {n a b p : Nat} (_hp : IsPrime p)
    (ha : a ∈ railHits n p) (hb : b ∈ railHits n p) (hlt : a < b) :
    p ≤ b - a := by
  have hd := rail_spacing_of_mem ha hb (Nat.le_of_lt hlt)
  have hpos : 0 < b - a := by omega
  exact Nat.le_of_dvd hpos hd

theorem prime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1
  omega

theorem prime_ge_two {p : Nat} (hp : IsPrime p) : 2 ≤ p :=
  Nat.succ_le_of_lt hp.1

/-- **Shell count.** On a prime rail `p`, the number of hits in dyadic
shell `k ≥ 1` is at most `(2^k - 1) / p + 1`. The same bound holds for
the truncated shell below `n`. -/
theorem rail_shell_count_le {n p k : Nat}
    (hp : IsPrime p) (hk : 1 ≤ k) :
    (shellHits n p k).length ≤ (2 ^ k - 1) / p + 1 := by
  have hp0 := prime_pos hp
  have hbound := length_le_of_spaced (xs := shellHits n p k)
    (lo := 2 ^ k) (hi := 2 ^ (k + 1) - 1) hp0
    (shellHits_nodup n p k)
    (fun a ha => (shell_lo_hi (mem_shellHits.mp ha).2 hk).1)
    (fun a ha => by
      have := (shell_lo_hi (mem_shellHits.mp ha).2 hk).2
      omega)
    (fun a ha b hb hlt =>
      rail_gap_of_prime hp (mem_shellHits.mp ha).1 (mem_shellHits.mp hb).1 hlt)
  have hwidth : 2 ^ (k + 1) - 1 - 2 ^ k = 2 ^ k - 1 := by
    rw [Nat.pow_succ]
    omega
  simpa [hwidth] using hbound

/-- Shell `0` contains only offsets `0` and `1`. A prime rail hits at most
one of them, because a common rail would force `p ∣ 1`. -/
theorem rail_shell0_count_le {n p : Nat} (hp : IsPrime p) :
    (shellHits n p 0).length ≤ 1 := by
  match hxs : shellHits n p 0 with
  | [] => simp
  | [a] => simp
  | a :: b :: rest =>
      have ha : a ∈ shellHits n p 0 := by simp [hxs]
      have hb : b ∈ shellHits n p 0 := by simp [hxs]
      have ha1 : a ≤ 1 := (shell_eq_zero).mp (mem_shellHits.mp ha).2
      have hb1 : b ≤ 1 := (shell_eq_zero).mp (mem_shellHits.mp hb).2
      have hne : a ≠ b := by
        have hnd := shellHits_nodup n p 0
        rw [hxs] at hnd
        intro he
        exact (List.nodup_cons.mp hnd).1 (by simp [he])
      -- a,b ∈ {0,1} and distinct, so {a,b} = {0,1} in some order.
      have hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
      have hmemA := (mem_railHits.mp (mem_shellHits.mp ha).1).2
      have hmemB := (mem_railHits.mp (mem_shellHits.mp hb).1).2
      have hp2 := prime_ge_two hp
      cases hab with
      | inl h =>
          have : p ∣ n := by simpa [h.1] using hmemA
          have : p ∣ n - 1 := by simpa [h.2] using hmemB
          have hd : p ∣ 1 := by
            have := Nat.dvd_sub (by simpa [h.1] using hmemA) (by simpa [h.2] using hmemB)
            -- n - (n-1) = 1 when n > 1; if n ≤ 1 the second hit cannot exist below n.
            have hn : 1 < n := by
              have := (mem_railHits.mp (mem_shellHits.mp hb).1).1
              omega
            have := Nat.dvd_sub (by simpa [h.1] using hmemA)
              (by simpa [h.2] using hmemB)
            rwa [show n - (n - 1) = 1 by omega] at this
          have := Nat.le_of_dvd (by decide : 0 < 1) hd
          omega
      | inr h =>
          have hn : 1 < n := by
            have := (mem_railHits.mp (mem_shellHits.mp ha).1).1
            omega
          have hd : p ∣ 1 := by
            have := Nat.dvd_sub (by simpa [h.2] using hmemB)
              (by simpa [h.1] using hmemA)
            rwa [show n - (n - 1) = 1 by omega] at this
          have := Nat.le_of_dvd (by decide : 0 < 1) hd
          omega

/-- **One rung per shell.** If `p ≥ 2^k` and `k ≥ 1`, rail `p` hits dyadic
shell `k` at most once: two hits would differ by at least `p ≥ 2^k`,
while the shell diameter is `2^k - 1`. -/
theorem one_rung_per_shell {n p k : Nat}
    (hp : IsPrime p) (hk : 1 ≤ k) (hpShell : 2 ^ k ≤ p) :
    (shellHits n p k).length ≤ 1 := by
  have hcount := rail_shell_count_le (n := n) hp hk
  have hdiv : (2 ^ k - 1) / p = 0 :=
    Nat.div_eq_of_lt (by
      have : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide)
      omega)
  omega

/-- Diameter form of the one-rung threshold: two distinct hits in shell
`k ≥ 1` force the rail to be strictly smaller than `2^k`. -/
theorem two_hits_force_rail_lt_shell {n a b p k : Nat}
    (hp : IsPrime p) (hk : 1 ≤ k)
    (ha : a ∈ shellHits n p k) (hb : b ∈ shellHits n p k) (hne : a ≠ b) :
    p < 2 ^ k := by
  have hlt : a < b ∨ b < a := Nat.lt_or_gt_of_ne hne
  cases hlt with
  | inl h =>
      have hgap := rail_gap_of_prime hp
        (mem_shellHits.mp ha).1 (mem_shellHits.mp hb).1 h
      have hdiam := shell_diam (mem_shellHits.mp ha).2 (mem_shellHits.mp hb).2
        hk (Nat.le_of_lt h)
      omega
  | inr h =>
      have hgap := rail_gap_of_prime hp
        (mem_shellHits.mp hb).1 (mem_shellHits.mp ha).1 h
      have hdiam := shell_diam (mem_shellHits.mp hb).2 (mem_shellHits.mp ha).2
        hk (Nat.le_of_lt h)
      omega

/-- The threshold `p ≥ 2^k` is sharp: `p = 2^k - 1` can place two hits in
shell `k`. Witness: endpoint `22`, rail `7`, shell `3`, offsets `8` and `15`. -/
theorem two_rungs_when_p_eq_pow_sub_one :
    8 ∈ shellHits 22 7 3 ∧ 15 ∈ shellHits 22 7 3 ∧
      7 = 2 ^ 3 - 1 ∧ (shellHits 22 7 3).length = 2 := by
  decide

/-! ## Late/rough height: at most one late rung per rail -/

/-- **Late uniqueness.** A prime rail carries at most one late hit.
Two offsets `a < b < p` on the same rail would force `p ∣ b - a` with
`0 < b - a < p`. -/
theorem late_rail_unique {n a b p : Nat} (_hp : IsPrime p)
    (ha : LateOnRail n a p) (hb : LateOnRail n b p) : a = b := by
  by_cases hab : a = b
  · exact hab
  · have hlt : a < b ∨ b < a := Nat.lt_or_gt_of_ne hab
    cases hlt with
    | inl h =>
        have hd := rail_spacing ha.1 hb.1 (Nat.le_of_lt h)
        have hpos : 0 < b - a := by omega
        have : p ≤ b - a := Nat.le_of_dvd hpos hd
        have : b - a < p := by
          have := ha.2
          have := hb.2
          omega
        omega
    | inr h =>
        have hd := rail_spacing hb.1 ha.1 (Nat.le_of_lt h)
        have hpos : 0 < a - b := by omega
        have : p ≤ a - b := Nat.le_of_dvd hpos hd
        have : a - b < p := by
          have := ha.2
          have := hb.2
          omega
        omega

theorem lateHits_length_le_one {n p : Nat} (hp : IsPrime p) :
    (lateHits n p).length ≤ 1 := by
  match hxs : lateHits n p with
  | [] => simp
  | [_] => simp
  | a :: b :: _ =>
      have ha : a ∈ lateHits n p := by simp [hxs]
      have hb : b ∈ lateHits n p := by simp [hxs]
      have haL : LateOnRail n a p :=
        ⟨mem_railHits.mp (mem_lateHits.mp ha).1, (mem_lateHits.mp ha).2⟩
      have hbL : LateOnRail n b p :=
        ⟨mem_railHits.mp (mem_lateHits.mp hb).1, (mem_lateHits.mp hb).2⟩
      have heq : a = b := late_rail_unique hp haL hbL
      have hnd := lateHits_nodup n p
      rw [hxs] at hnd
      have hne : a ≠ b := by
        intro he
        exact (List.nodup_cons.mp hnd).1 (by simp [he])
      exact (hne heq).elim

/-- The unique late offset on rail `p`, when it exists below `n`, is the
residue `n % p`. -/
theorem late_hit_eq_mod {n a p : Nat} (hp : 0 < p)
    (h : LateOnRail n a p) : a = n % p := by
  have han := h.1.1
  have hd := h.1.2
  have hlt := h.2
  have hmod : n % p = a % p := by
    have hna : n - a + a = n := Nat.sub_add_cancel (Nat.le_of_lt han)
    have hzero : (n - a) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    calc n % p
        = (n - a + a) % p := by rw [hna]
      _ = ((n - a) % p + a % p) % p := Nat.add_mod _ _ _
      _ = (0 + a % p) % p := by rw [hzero]
      _ = (a % p) % p := by rw [Nat.zero_add]
      _ = a % p := Nat.mod_eq_of_lt (Nat.mod_lt a hp)
  have : a % p = a := Nat.mod_eq_of_lt hlt
  omega

/-! ## Multi-rail spacing and capacity -/

/-- Product form of `separation`: shared rails `ps` force `ps.prod ∣ b - a`. -/
theorem multi_rail_spacing {n a b : Nat} {ps : List Nat}
    (ha : Rung n a ps) (hb : Rung n b ps) (hab : a ≤ b) :
    ps.prod ∣ b - a :=
  separation ha hb hab

theorem multi_rail_gap {n a b : Nat} {ps : List Nat}
    (ha : Rung n a ps) (hb : Rung n b ps) (hlt : a < b)
    (_hprod : 0 < ps.prod) : ps.prod ≤ b - a := by
  have hd := multi_rail_spacing ha hb (Nat.le_of_lt hlt)
  have : 0 < b - a := by omega
  exact Nat.le_of_dvd this hd

/-- Two-rail rough intersections remain impossible below both rails, by
`no_two_common_rough_rails`. Recorded here as the multi-rail obstruction
that single-rail counting does not replace. -/
theorem two_rail_rough_obstruction {n a b p q : Nat}
    (ha : Rung n a [p, q]) (hb : Rung n b [p, q])
    (hab : a < b) (hp : b < p) (hq : 1 < q) : False :=
  no_two_common_rough_rails ha hb hab hp hq

/-- Helix capacity is unchanged on every shell: `helix_capacity`. -/
theorem shell_capacity {n a : Nat} {ps : List Nat} (h : Rung n a ps) :
    ps.prod ≤ n - a ∧ a < n :=
  helix_capacity h

/-! ## Scaled pricing across shells -/

theorem scaledCharge_le_length {k : Nat} :
    ∀ xs : List Nat, (∀ a ∈ xs, a = 0 ∨ 2 ^ k ≤ a) →
      scaledCharge k xs ≤ xs.length
  | [], _ => by simp [scaledCharge]
  | a :: rest, h => by
      have ha := h a (by simp)
      have hrest : ∀ b ∈ rest, b = 0 ∨ 2 ^ k ≤ b := fun b hb =>
        h b (List.mem_cons_of_mem a hb)
      have ih := scaledCharge_le_length rest hrest
      simp only [scaledCharge, List.length_cons]
      by_cases ha0 : a = 0
      · simp [ha0]
        omega
      · have hle : 2 ^ k ≤ a := ha.resolve_left ha0
        have hdiv : (2 ^ k) / a ≤ 1 := by
          have ha0' : 0 < a := Nat.pos_of_ne_zero ha0
          have : (2 ^ k) / a ≤ a / a := Nat.div_le_div_right hle
          simpa [Nat.div_self ha0'] using this
        simp [ha0]
        omega

theorem shellHits_scaled_lower {n p k a : Nat} (hk : 1 ≤ k)
    (ha : a ∈ shellHits n p k) : 2 ^ k ≤ a :=
  (shell_lo_hi (mem_shellHits.mp ha).2 hk).1

/-- **Shell pricing.** In shell `k ≥ 1`, the scaled charge of a prime rail
is at most the hit count, hence at most `(2^k - 1) / p + 1`. -/
theorem rail_shell_price_le {n p k : Nat}
    (hp : IsPrime p) (hk : 1 ≤ k) :
    scaledCharge k (shellHits n p k) ≤ (2 ^ k - 1) / p + 1 := by
  have hlen := rail_shell_count_le (n := n) hp hk
  have hsc := scaledCharge_le_length (k := k) (shellHits n p k) (fun a ha =>
    Or.inr (shellHits_scaled_lower hk ha))
  exact Nat.le_trans hsc hlen

/-- Once `p ≥ 2^k`, the shell price is at most `1`. -/
theorem rail_shell_price_le_one {n p k : Nat}
    (hp : IsPrime p) (hk : 1 ≤ k) (hpShell : 2 ^ k ≤ p) :
    scaledCharge k (shellHits n p k) ≤ 1 := by
  have hlen := one_rung_per_shell (n := n) hp hk hpShell
  have hsc := scaledCharge_le_length (k := k) (shellHits n p k) (fun a ha =>
    Or.inr (shellHits_scaled_lower hk ha))
  exact Nat.le_trans hsc hlen

/-- **Late price.** A prime rail contributes scaled charge at most `1`
from its unique late hit (offset `0` contributes `0`). -/
theorem late_rail_price_le_one {n p : Nat} (hp : IsPrime p) :
    scaledCharge 0 (lateHits n p) ≤ 1 := by
  have hlen := lateHits_length_le_one (n := n) hp
  have hsc := scaledCharge_le_length (k := 0) (lateHits n p) (fun a _ => by
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · exact Or.inr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero ha0)))
  exact Nat.le_trans hsc hlen

/-- Total unfiltered rail hits below `n` are spaced by `p`, hence at most
`(n - 1) / p + 1` when `n > 0`. -/
theorem rail_total_count_le {n p : Nat} (hp : IsPrime p) (hn : 0 < n) :
    (railHits n p).length ≤ (n - 1) / p + 1 := by
  refine length_le_of_spaced (lo := 0) (hi := n - 1) (prime_pos hp)
    (railHits_nodup n p) ?_ ?_ ?_
  · intro a _; exact Nat.zero_le a
  · intro a ha
    have := (mem_railHits.mp ha).1
    omega
  · intro a ha b hb hlt
    exact rail_gap_of_prime hp ha hb hlt

/-! ## Load-bearing negative controls -/

/-- Dropping the late/rough height filter: unfiltered rail `2` at endpoint
`17` has eight positive hits and scaled harmonic mass `91072 > 90090 = 2L`
against `L = 45045`. A uniform price of `2` is already false. -/
theorem unfiltered_rail2_price_gt_two :
    scaledHarm 45045 [1, 3, 5, 7, 9, 11, 13, 15] = 91072 ∧
      2 * 45045 = 90090 ∧
      90090 < 91072 ∧
      railHits 17 2 = [1, 3, 5, 7, 9, 11, 13, 15] := by
  decide

/-- Dropping primality: modulus `1` divides every difference, so shell `3`
below endpoint `22` contains all eight offsets. The prime-rail count bound
`(8 - 1) / 1 + 1 = 8` is saturated, and the one-rung threshold fails. -/
theorem composite_modulus_fills_shell :
    ((List.range 22).filter fun a =>
        decide (1 ∣ 22 - a) && (shell a == 3)).length = 8 ∧
      ¬ IsPrime 1 := by
  constructor
  · decide
  · intro h
    have := h.1
    omega

/-- Dropping rail separation: eight consecutive offsets in shell `3` violate
the prime-rail count bound for `p = 7`, which allows at most `2` hits. -/
theorem dropping_separation_breaks_shell_count :
    ([8, 9, 10, 11, 12, 13, 14, 15] : List Nat).length = 8 ∧
      (2 ^ 3 - 1) / 7 + 1 = 2 ∧
      ¬ (8 ≤ 2) := by
  decide

/-- The late filter is load-bearing for uniqueness: without `a < p`, rail
`7` at endpoint `22` carries two hits in one shell. -/
theorem dropping_late_height_allows_two_hits :
    8 ∈ railHits 22 7 ∧ 15 ∈ railHits 22 7 ∧ 8 ≠ 15 ∧
      ¬ (8 < 7) := by
  decide

/-! ## Exact wall and conditional reduction -/

/-- Per-rail late uniqueness, packaged as the Lemma L price. -/
def LemmaLPrice : Prop :=
  ∀ n p : Nat, IsPrime p → (lateHits n p).length ≤ 1

theorem lemmaL_price : LemmaLPrice :=
  fun _ _ hp => lateHits_length_le_one hp

/-- Computational late-rail test used only in finite witnesses. The
unbounded `IsPrime` quantifier is replaced by a bounded divisor scan. -/
def isPrimeBool (p : Nat) : Bool :=
  decide (1 < p) &&
    (List.range (p + 1)).all fun d =>
      !(decide (d ∣ p)) || d == 1 || d == p

def lateBlockedBool (n a : Nat) : Bool :=
  (List.range n).any fun p =>
    isPrimeBool p && decide (p ∣ n - a) && decide (a < p)

def lateBlockedOffsets (n : Nat) : List Nat :=
  (List.range n).filter fun a => lateBlockedBool n a

/-- Finite growth of distinct late-blocked offsets: the count is `10` at
`n = 32` and `16` at `n = 70`. Per-rail uniqueness is compatible with a
growing global late-offset set. -/
theorem late_blocked_count_grows :
    (lateBlockedOffsets 32).length = 10 ∧
      (lateBlockedOffsets 70).length = 16 ∧
      (lateBlockedOffsets 32).length < (lateBlockedOffsets 70).length := by
  decide

/-- **EXACT WALL.** Lemma L prices each prime rail by at most one late
rung. It does not bound the number of distinct late-blocked offsets, and
it does not compare the collapsed late-offset harmonic mass with forced
weight at the same endpoint. The missing implication is a same-endpoint
multi-rail collapse:

`LateCollapse`: the global late-blocker charge at endpoint `n` is at most
the sum of the per-rail late prices after identifying shared offsets,

together with a forced-weight comparison at that same `n`.

The reduction below is the only implication Lemma L currently supports:
if a coupling charges every distinct late-blocked offset to a distinct
prime rail, then the global late-offset count is at most the number of
those rails. -/
def LateCollapse (n : Nat) (offs rails : List Nat) : Prop :=
  offs.Nodup ∧ rails.Nodup ∧ offs.length ≤ rails.length ∧
    (∀ p ∈ rails, IsPrime p) ∧
    ∀ a ∈ offs, ∃ p ∈ rails, LateOnRail n a p

theorem late_count_le_of_collapse {n : Nat} {offs rails : List Nat}
    (h : LateCollapse n offs rails) : offs.length ≤ rails.length :=
  h.2.2.1

/-- Conditional reduction: Lemma L supplies the per-rail length bound;
a collapse hypothesis supplies the global count. The harmonic comparison
with forced weight is not part of this reduction and remains the wall. -/
theorem lemmaL_global_count_of_collapse {n : Nat} {offs rails : List Nat}
    (_hL : LemmaLPrice) (hC : LateCollapse n offs rails) :
    offs.length ≤ rails.length :=
  late_count_le_of_collapse hC

/-- Boundary: empty endpoint, singleton late hit, modulus two. -/
theorem lemmaL_boundary :
    railHits 0 2 = [] ∧
      lateHits 5 3 = [2] ∧
      shellHits 8 2 0 = [0] ∧
      shellHits 9 2 0 = [1] ∧
      (lateHits 17 2).length = 1 := by
  decide

#print axioms rail_spacing
#print axioms rail_shell_count_le
#print axioms rail_shell0_count_le
#print axioms one_rung_per_shell
#print axioms two_hits_force_rail_lt_shell
#print axioms two_rungs_when_p_eq_pow_sub_one
#print axioms late_rail_unique
#print axioms lateHits_length_le_one
#print axioms late_hit_eq_mod
#print axioms multi_rail_spacing
#print axioms two_rail_rough_obstruction
#print axioms shell_capacity
#print axioms rail_shell_price_le
#print axioms rail_shell_price_le_one
#print axioms late_rail_price_le_one
#print axioms rail_total_count_le
#print axioms unfiltered_rail2_price_gt_two
#print axioms composite_modulus_fills_shell
#print axioms dropping_separation_breaks_shell_count
#print axioms dropping_late_height_allows_two_hits
#print axioms late_blocked_count_grows
#print axioms lemmaL_price
#print axioms lemmaL_global_count_of_collapse
#print axioms lemmaL_boundary

end Erdos460.CausalIncidenceComplex
