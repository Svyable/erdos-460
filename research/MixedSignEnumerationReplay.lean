module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Rat.Floor

@[expose] public section

namespace Erdos460.MixedSignEnumerationReplay

/-!
# Erdős 460 mixed covariance — enumeration Lean replay, bottom half (REDUCTION)

**Status: REDUCTION.** This file does NOT prove Erdős 460, does NOT prove
`R(n) → ∞`, and is not a Palomar submission (no `formal-conjectures` 460
statement exists upstream). `M_D < 0` remains a statement about the
profinite model.

`research/MixedSignIntervalCert.md` (#40/#41) left the exact residual:
"the enumeration/recurrence execution is certified in C, not replayed
inside Lean (kernel replay of 148k prime sums is the remaining gap;
rounding rules and assembly are Lean-proved)."

This file kernel-replays the **enumerated bottom** half of
`research/mixed-sign-core-interval-cert.c` inside Lean:

* the `a_d, H(d), u_d = 2H(d)a_d/d`, odd-prefix tables for `d ≤ 255`
  (same recurrence, same scale `S = 2^60`, same outward rounding:
  floor division for `lo`, ceil division for `hi`, endpoint min/max
  for interval products);
* the enumeration of odd squarefree `s ≤ 200000` with largest prime
  factor `L ≤ 101` (`c_s = ∏_{q|s} 1/(q-2)` tracked by its scaled
  upper endpoint), in the same recursion order as the C `rec`;
* per item, `bottom = u_T - (pref[T] - pref[L-1]) / s` with
  `T` the least odd `≥ L` coprime to `s`, clamped by `iv_up`, times
  `c_s`, summed by upper endpoints.

`enumResult_eq` is proved by `decide +kernel`: the Lean kernel itself
recomputes the enumeration and obtains count `4564` and scaled upper
endpoint `64236373285945390`, i.e. enumerated bottom
`≤ 64236373285945390 / 2^60 ≤ 0.05572`, matching the C certificate's
`enumerated bottom hi 0.055716172375369` digit for digit at the scaled
integer level.  No `native_decide`, so no `Lean.ofReduceBool` axiom:
`#print axioms` below is standard only.

Soundness lemmas `bottom_le_of_mem` / `term_le_of_mem` connect the
checker arithmetic to rational bounds: if the table endpoints contain
the true `u_T, pref[T], pref[L-1]` at scale `S` (the rounding-rule
soundness proved in `MixedSignIntervalCert.lean`, input here) and
`0 ≤ c ≤ cHi / S`, then `c * max 0 bottom ≤ termHi / S` for the
checker's per-item term.  The identification of the tables with the
true `a_d/H(d)/u_d` values is by the copied recurrence; a full
induction over the table fold is not formalized here.

**Exact residual after this flip:** the enumerated *prime* half
(`prime_deficit_sup_hi` over 148k primes, `enumerated prime hi
0.066385445697962`), the two grouped tails, `parity_C(99)`, and the
small-`D` check remain certified in C only; the expansion identity /
block / deficit argument remains the written proof of
`MixedSignCoreBound.md`.  `E_C ≤ 0`, exact `M_∞`, rate, and ML-460
`T(n) → ∞` are unchanged/open.
-/

/-- Fixed-point scale, as in the C certificate. -/
def S : Int := 2 ^ 60

/-- Integer interval `[lo, hi]` at scale `S`. -/
abbrev Iv := Int × Int

/-- Ceil division (denominator positive in all uses). -/
def ceilDiv (a b : Int) : Int := - ((-a) / b)

/-- Multiplication by a nonnegative exact rational with outward
rounding: the C `iv_mulrat` for `num ≥ 0` (Lean `Int` division is
floor division for positive denominators). -/
def ivMulRat (x : Iv) (num den : Int) : Iv :=
  (x.1 * num / den, ceilDiv (x.2 * num) den)

/-- Interval product with outward rescaling by `S`: endpoint min/max,
the C `iv_mul`. -/
def ivMul (x y : Iv) : Iv :=
  let a := x.1 * y.1
  let b := x.1 * y.2
  let c := x.2 * y.1
  let d := x.2 * y.2
  (min (min (a / S) (b / S)) (min (c / S) (d / S)),
   max (max (ceilDiv a S) (ceilDiv b S)) (max (ceilDiv c S) (ceilDiv d S)))

/-- Primes `≤ 255` (table recurrence range). -/
def primes255 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
   139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251]

/-- Odd primes `≤ 101` (enumeration prime factors). -/
def oddPrimes101 : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101]

/-- Table state: `a_d`, `H(d)`, odd prefix sum, and the `u`/`pref`
tables indexed by `d` (entry `0` is `(0,0)`). -/
structure St where
  a : Iv
  H : Iv
  pref : Iv
  us : List Iv
  prefs : List Iv

/-- One recurrence step at `d`, mirroring the C loop body:
at prime `q = d`, `a *= (q-1)/q` and (odd `q`) `H *= 1 - 1/(q-1)^2`;
then `u_d = 2 H a / d`, accumulated into the odd prefix sum. -/
def step (st : St) (d : Nat) : St :=
  let aH : Iv × Iv := if primes255.contains d then
      (ivMulRat st.a (d - 1 : Int) d,
       if d > 2 then
         ivMulRat st.H (((d - 1) * (d - 1) - 1 : Nat) : Int)
           (((d - 1) * (d - 1) : Nat) : Int)
       else st.H)
    else (st.a, st.H)
  let u := ivMulRat (ivMul aH.2 aH.1) 2 d
  let pref := if d % 2 = 1 then (st.pref.1 + u.1, st.pref.2 + u.2) else st.pref
  ⟨aH.1, aH.2, pref, st.us ++ [u], st.prefs ++ [pref]⟩

/-- Tables for `d ≤ 255`, from `a = H = 1`. -/
def smallSt : St :=
  (List.range 255).foldl (fun st i => step st (i + 1))
    ⟨(S, S), (S, S), (0, 0), [(0, 0)], [(0, 0)]⟩

/-- Least odd `T ≥ L` coprime to `s` (fuel-bounded search; the C
`while (T % 2 == 0 || igcd(T, s) != 1) T++`). -/
def findT (s L : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, t => t
    | fuel + 1, t => if t % 2 = 1 && Nat.gcd t s = 1 then t else go fuel (t + 1)
  go 300 L

/-- Scaled upper endpoint of `bottom = u_T - (pref[T] - pref[L-1]) / s`:
`uHi[T] - floor((prefLo[T] - prefHi[L-1]) / s)`, the `hi` component of
the C `iv_sub u_small[T] (iv_mulrat (iv_sub pref_small[T] pref_small[L-1]) 1 s)`. -/
def bottomHi (s L : Nat) : Int :=
  let T := findT s L
  let uHi := (smallSt.us.getD T (0, 0)).2
  let prefLoT := (smallSt.prefs.getD T (0, 0)).1
  let prefHiLm1 := (smallSt.prefs.getD (L - 1) (0, 0)).2
  uHi - (prefLoT - prefHiLm1) / (s : Int)

/-- Enumeration recursion, same order as the C `rec`: at each odd prime
`q ≤ 101` with `s * q ≤ 200000`, emit item `(s*q, q)` with
`cHi := ceil(cHi / (q-2))`, add the clamped bottom term
`ceil(cHi * max 0 bottomHi / S)` to the accumulator, recurse on the
remaining primes both including and excluding `q`.  Returns
`(count, scaled upper endpoint of enumerated bottom)`. -/
def enumRec : List Nat → Nat → Int → Nat × Int → Nat × Int
  | [], _, _, acc => acc
  | q :: qs, s, cHi, acc =>
      let acc' := if s * q ≤ 200000 then
          let cHi' := ceilDiv cHi (q - 2 : Int)
          let term := ceilDiv (cHi' * max 0 (bottomHi (s * q) q)) S
          enumRec qs (s * q) cHi' (acc.1 + 1, acc.2 + term)
        else acc
      enumRec qs s cHi acc'

/-- The enumerated-bottom checker: count and scaled upper endpoint. -/
def enumResult : Nat × Int := enumRec oddPrimes101 1 S (0, 0)

set_option maxRecDepth 1000000 in
/-- **Kernel replay of the enumerated bottom.**  The Lean kernel
recomputes the full enumeration (4564 items, tables to `d = 255`,
scale `2^60` outward rounding) and obtains exactly the C
certificate's scaled upper endpoint.  `decide +kernel`, no
`native_decide`: standard axioms only. -/
theorem enumResult_eq : enumResult = (4564, 64236373285945390) := by
  decide +kernel

/-- Rational form: enumerated bottom `≤ 0.05572` (C: `hi
0.055716172375369`), given the identification of the checker sum with
the true enumerated bottom sum via `term_le_of_mem` below and the
rounding soundness of `MixedSignIntervalCert.lean`. -/
theorem enumHi_le : (64236373285945390 : ℚ) / 2 ^ 60 ≤ 5572 / 100000 := by
  norm_num

/-! ## Soundness of the checker arithmetic (rational level) -/

theorem floorDiv_le {a b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℚ) ≤ (a : ℚ) / b := by
  have h := Int.emod_add_mul_ediv a b
  have hm := Int.emod_nonneg a (ne_of_gt hb)
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  have hcast : (b : ℚ) * ((a / b : ℤ) : ℚ) ≤ a := by
    have h2 : b * (a / b) ≤ a := by omega
    exact_mod_cast h2
  linarith [hcast]

theorem bottom_le_of_mem {u prefT prefLm1 : ℚ} {uHi prefLoT prefHiLm1 s : ℤ}
    (hs : 0 < s)
    (hu : u ≤ uHi / 2 ^ 60)
    (hpT : prefLoT / 2 ^ 60 ≤ prefT)
    (hpL : prefLm1 ≤ prefHiLm1 / 2 ^ 60) :
    u - (prefT - prefLm1) / s
      ≤ (uHi - (prefLoT - prefHiLm1) / s : ℤ) / 2 ^ 60 := by
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have hS : (0 : ℚ) < 2 ^ 60 := by positivity
  have hfloor : (((prefLoT - prefHiLm1) / s : ℤ) : ℚ)
      ≤ (prefLoT - prefHiLm1 : ℚ) / s := by
    have h := floorDiv_le (a := prefLoT - prefHiLm1) hs
    push_cast at h
    linarith [h]
  have hdiff : (prefLoT - prefHiLm1 : ℚ) / 2 ^ 60 ≤ prefT - prefLm1 := by
    have e : (prefLoT - prefHiLm1 : ℚ) / 2 ^ 60
        = prefLoT / 2 ^ 60 - prefHiLm1 / 2 ^ 60 := by ring
    rw [e]; linarith
  have hdiv : (prefLoT - prefHiLm1 : ℚ) / (s * 2 ^ 60)
      ≤ (prefT - prefLm1) / s := by
    have e : (prefLoT - prefHiLm1 : ℚ) / (s * 2 ^ 60)
        = ((prefLoT - prefHiLm1 : ℚ) / 2 ^ 60) / s := by ring
    rw [e]
    exact div_le_div_of_nonneg_right hdiff hs'.le
  have hrhs : (uHi : ℚ) / 2 ^ 60 - (prefLoT - prefHiLm1 : ℚ) / (s * 2 ^ 60)
      ≤ ((uHi - (prefLoT - prefHiLm1) / s : ℤ) : ℚ) / 2 ^ 60 := by
    have e1 : ((uHi - (prefLoT - prefHiLm1) / s : ℤ) : ℚ) / 2 ^ 60
        = uHi / 2 ^ 60 - (((prefLoT - prefHiLm1) / s : ℤ) : ℚ) / 2 ^ 60 := by
      push_cast; ring
    rw [e1]
    have e2 : (prefLoT - prefHiLm1 : ℚ) / (s * 2 ^ 60)
        = ((prefLoT - prefHiLm1 : ℚ) / s) / 2 ^ 60 := by ring
    rw [e2]
    linarith [div_le_div_of_nonneg_right hfloor hS.le]
  linarith [hu, hdiv, hrhs]

theorem ceilDiv_ge {a : ℤ} : (a : ℚ) / 2 ^ 60 ≤ ceilDiv a (2 ^ 60) := by
  unfold ceilDiv
  have h := floorDiv_le (a := -a) (b := (2:ℤ) ^ 60) (by positivity)
  push_cast at h ⊢
  linarith

theorem term_le_of_mem {c bottom : ℚ} {cHi bottomHi : ℤ}
    (_hc0 : 0 ≤ c) (hcHi : 0 ≤ cHi)
    (hc : c ≤ cHi / 2 ^ 60)
    (hbottom : bottom ≤ bottomHi / 2 ^ 60) :
    c * max 0 bottom
      ≤ ceilDiv (cHi * max 0 bottomHi) (2 ^ 60) / 2 ^ 60 := by
  have hS : (0 : ℚ) < 2 ^ 60 := by positivity
  have hmax : max 0 bottom ≤ max 0 (bottomHi : ℚ) / 2 ^ 60 := by
    rw [← max_div_div_right hS.le]
    simp only [zero_div]
    exact max_le_max le_rfl hbottom
  have hprod : c * max 0 bottom
      ≤ (cHi * max 0 (bottomHi : ℚ)) / (2 ^ 60 * 2 ^ 60) := by
    have h1 : c * max 0 bottom ≤ (cHi / 2 ^ 60) * (max 0 (bottomHi : ℚ) / 2 ^ 60) :=
      mul_le_mul hc hmax (le_max_left _ _) (by positivity)
    have e : (cHi / 2 ^ 60 : ℚ) * (max 0 (bottomHi : ℚ) / 2 ^ 60)
        = (cHi * max 0 (bottomHi : ℚ)) / (2 ^ 60 * 2 ^ 60) := by ring
    linarith [h1]
  have hceil := ceilDiv_ge (a := cHi * max 0 bottomHi)
  have e2 : ((cHi * max 0 bottomHi : ℤ) : ℚ) = cHi * max 0 (bottomHi : ℚ) := by
    push_cast; ring
  rw [e2] at hceil
  have h3 : (cHi * max 0 (bottomHi : ℚ)) / (2 ^ 60 * 2 ^ 60)
      ≤ ceilDiv (cHi * max 0 bottomHi) (2 ^ 60) / 2 ^ 60 := by
    have e3 : (cHi * max 0 (bottomHi : ℚ)) / (2 ^ 60 * 2 ^ 60)
        = ((cHi * max 0 (bottomHi : ℚ)) / 2 ^ 60) / 2 ^ 60 := by ring
    rw [e3]
    exact div_le_div_of_nonneg_right hceil hS.le
  linarith [hprod, h3]


#print axioms enumResult_eq
#print axioms enumHi_le
#print axioms bottom_le_of_mem
#print axioms ceilDiv_ge
#print axioms term_le_of_mem

end Erdos460.MixedSignEnumerationReplay
