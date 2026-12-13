import «research».«cone-witness».ConeWitness

/-! A local, nonperiodic low-count cone and exact integer moment transport.
The offset family is the actual all-small-divisor screen. No probability,
independence, or full-period approximation is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace Erdos460.LocalBridge
open Erdos460.ConeWitness

theorem sum_zero (n : Nat) : sumI (fun _ => (0 : Int)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumI, ih]; omega

theorem sum_add (f g : Nat → Int) (n : Nat) :
    sumI (fun i => f i+g i) n = sumI f n+sumI g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumI, ih]; omega

theorem sum_scale (c : Int) (f : Nat → Int) (n : Nat) :
    sumI (fun i => c*f i) n = c*sumI f n := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI, ih]; grind

theorem sum_comm (f : Nat → Nat → Int) (m n : Nat) :
    sumI (fun i => sumI (f i) n) m =
      sumI (fun j => sumI (fun i => f i j) m) n := by
  induction m with
  | zero =>
    change 0 = sumI (fun _ => (0 : Int)) n
    rw [sum_zero]
  | succ m ih =>
    simp only [sumI, ih, sum_add]

/-- A low count, not merely a zero, forces a cubic defect on its forward cone. -/
theorem local_low_cone (C : Nat → Int) (k : Int) (r z : Nat)
    (hs : RiseBound C) (hz : C z ≤ k-(r : Int)) :
    (r : Int)*((r : Int)+1)*((r : Int)+2) ≤
      3*sumI (fun i => rootDefect k (C (z+i))) (r+1) := by
  have hl : sumI (fun i => ((r : Int)-(i : Int))*((r : Int)-(i : Int)+1)) (r+1) ≤
      sumI (fun i => rootDefect k (C (z+i))) (r+1) := by
    apply sum_le
    intro i hi
    have h := rise_forward_bound C hs z i
    have hh := root_cone_lower k (C (z+i)) (k-(r : Int)+(i : Int))
      (by omega) (by omega)
    unfold rootDefect at hh ⊢
    grind
  have hr := reverse_ramp_sum (r : Int) (r+1)
  have hc : ((r+1 : Nat) : Int) = (r : Int)+1 := by omega
  rw [hc, show (r : Int)+1-((r : Int)+1)=0 by omega] at hr
  have he : cubic ((r : Int)+1)-cubic 0 =
      (r : Int)*((r : Int)+1)*((r : Int)+2) := by
    unfold cubic
    grind
  rw [he] at hr
  omega

/-- No periodicity. The certificate covers the interval after reserving
r genuine endpoint positions at its right boundary. -/
theorem local_interval_lower (C : Nat → Int) (k : Int) (r B N : Nat)
    (hs : RiseBound C)
    (hcert : 3*sumI (fun t => rootDefect k (C (B+t))) N <
      (r : Int)*((r : Int)+1)*((r : Int)+2)) :
    ∀ t, t+r < N → k-(r : Int) < C (B+t) := by
  intro t ht
  by_contra hn
  have hc := local_low_cone C k r (B+t) hs (by omega : C (B+t) ≤ k-(r : Int))
  let f := fun i : Nat => rootDefect k (C (B+i))
  have hp := sum_prefix_le f (t+(r+1)) N (by omega)
    (fun i => root_nonneg k (C (B+i)))
  rw [sum_append] at hp
  have h0 := sum_nonneg f t (fun i _ => root_nonneg k (C (B+i)))
  have he : sumI (fun i => f (t+i)) (r+1) =
      sumI (fun i => rootDefect k (C (B+t+i))) (r+1) := by
    apply sum_congr
    intro i _
    dsimp only [f]
    rw [Nat.add_assoc]
  rw [he] at hp
  change 3*sumI f N < _ at hcert
  omega

def row (F : Nat → Nat → Bool) (i x : Nat) : Int := bit (F i) (x+i)

def firstCounts (F : Nat → Nat → Bool) (H B N : Nat) : Int :=
  sumI (fun i => sumI (fun t => row F i (B+t)) N) H

def pairCounts (F : Nat → Nat → Bool) (H B N : Nat) : Int :=
  sumI (fun j => sumI (fun i => sumI
    (fun t => row F i (B+t)*row F j (B+t)) N) j) H

theorem first_moment_counts (F : Nat → Nat → Bool) (H B N : Nat) :
    sumI (fun t => nestedWindow F H (B+t)) N = firstCounts F H B N := by
  change sumI (fun t => sumI (fun i => row F i (B+t)) H) N = _
  exact sum_comm _ N H

theorem bit_square (A : Nat → Bool) (n : Nat) : bit A n * bit A n = bit A n := by
  unfold bit
  split <;> decide

theorem row_square (F : Nat → Nat → Bool) (H x : Nat) :
    nestedWindow F H x * nestedWindow F H x =
      nestedWindow F H x + 2*sumI
        (fun j => sumI (fun i => row F i x*row F j x) j) H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    have hstep : nestedWindow F (H+1) x = nestedWindow F H x+row F H x := rfl
    have hcross : sumI (fun i => row F i x*row F H x) H =
        row F H x*nestedWindow F H x := by
      have he : (fun i => row F i x*row F H x) =
          (fun i => row F H x*row F i x) := by
        funext i
        grind
      rw [he, sum_scale] <;> rfl
    have hb : row F H x*row F H x = row F H x := bit_square (F H) (x+H)
    rw [hstep, sumI, hcross]
    grind

theorem pair_moment_counts (F : Nat → Nat → Bool) (H B N : Nat) :
    sumI (fun t => sumI (fun j => sumI
      (fun i => row F i (B+t)*row F j (B+t)) j) H) N =
      pairCounts F H B N := by
  unfold pairCounts
  rw [sum_comm]
  apply sum_congr
  intro j _
  exact sum_comm _ N j

theorem second_moment_counts (F : Nat → Nat → Bool) (H B N : Nat) :
    sumI (fun t => nestedWindow F H (B+t)*nestedWindow F H (B+t)) N =
      firstCounts F H B N + 2*pairCounts F H B N := by
  have he := sum_congr
    (fun t => nestedWindow F H (B+t)*nestedWindow F H (B+t))
    (fun t => nestedWindow F H (B+t)+2*sumI (fun j => sumI
      (fun i => row F i (B+t)*row F j (B+t)) j) H) N
    (fun t _ => row_square F H (B+t))
  rw [he, sum_add, sum_scale, first_moment_counts, pair_moment_counts]

/-- Exact local defect from literal single and pair counts over the SAME
actual endpoint interval. No CRT-period main term is substituted. -/
theorem interval_defect_counts (F : Nat → Nat → Bool) (H B N : Nat) (k : Int) :
    sumI (fun t => rootDefect k (nestedWindow F H (B+t))) N =
      (N : Int)*k*(k+1)-2*k*firstCounts F H B N+2*pairCounts F H B N := by
  have h := moments_identity (fun t => nestedWindow F H (B+t)) k N
  rw [second_moment_counts, first_moment_counts] at h
  grind

/-- Explicit arithmetic-to-pointwise bridge, including a lower bound
greater than one when the target k-r is positive. -/
theorem nested_count_lower (F : Nat → Nat → Bool) (H B N r : Nat) (k : Int)
    (hm : ∀ i x, bit (F i) x ≤ bit (F (i+1)) x)
    (hcert : 3*((N : Int)*k*(k+1)-2*k*firstCounts F H B N+
      2*pairCounts F H B N) < (r : Int)*((r : Int)+1)*((r : Int)+2)) :
    ∀ t, t+r < N → k-(r : Int) < nestedWindow F H (B+t) := by
  apply local_interval_lower (nestedWindow F H) k r B N (nested_window_rise F H hm)
  rw [interval_defect_counts]
  exact hcert

/-- Equivalent to excluding all prime factors at most a. Testing ALL
divisors instead of only primes is deliberate; no omitted live factors. -/
def roughBit (a m : Nat) : Bool :=
  (List.range (a+1)).all (fun q => decide (2 ≤ q → ¬ q ∣ m))

theorem rough_spec (a m : Nat) :
    roughBit a m = true ↔ ∀ q, 2 ≤ q → q ≤ a → ¬ q ∣ m := by
  unfold roughBit
  rw [List.all_eq_true]
  constructor
  · intro h q hq hqa
    have hb := h q (List.mem_range.mpr (by omega))
    exact (of_decide_eq_true hb) hq
  · intro h q hq
    apply decide_eq_true
    intro hq2
    have hh := List.mem_range.mp hq
    exact h q hq2 (by omega)

def roughFamily (U i m : Nat) : Bool := roughBit (U-i) m

theorem rough_family_nested (U : Nat) :
    ∀ i x, bit (roughFamily U i) x ≤ bit (roughFamily U (i+1)) x := by
  intro i x
  by_cases h : roughBit (U-i) x = true
  · have hh : roughBit (U-(i+1)) x = true := (rough_spec _ _).mpr
      (fun q hq hqa => (rough_spec _ _).mp h q hq (by omega))
    simp [bit, roughFamily, h, hh]
  · have hf : roughBit (U-i) x = false := Bool.eq_false_iff.mpr h
    have hb := (bit_bounds (roughFamily U (i+1)) x).1
    simpa [bit, roughFamily, hf] using hb

theorem rough_coprime_earlier (n a b : Nat) (ha : a < n) (hb : b < a)
    (hr : roughBit a (n-a) = true) : Nat.gcd (n-a) (n-b) = 1 := by
  let g := Nat.gcd (n-a) (n-b)
  have hp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdiv : g ∣ a-b := by
    have hd := Nat.dvd_sub (Nat.gcd_dvd_right (n-a) (n-b))
      (Nat.gcd_dvd_left (n-a) (n-b))
    rw [show n-b-(n-a) = a-b by omega] at hd
    exact hd
  have hg := Nat.le_of_dvd (show 0 < a-b by omega) hdiv
  by_contra h
  have hg2 : 2 ≤ g := by
    change g ≠ 1 at h
    omega
  exact (rough_spec a (n-a)).mp hr g hg2 (by omega)
    (Nat.gcd_dvd_left (n-a) (n-b))

/-- The anchored greedy acceptance rule itself; no optimizer or
unconditioned endpoint substitution is allowed. -/
def GreedyRule (chosen : Nat → Bool) (n : Nat) : Prop :=
  chosen 0 = true ∧ ∀ a, 0 < a → a < n →
    (chosen a = true ↔ ∀ b, b < a → chosen b = true →
      Nat.gcd (n-a) (n-b) = 1)

theorem rough_forces_greedy (chosen : Nat → Bool) (n a : Nat)
    (hg : GreedyRule chosen n) (ha : 0 < a) (hn : a < n)
    (hr : roughBit a (n-a) = true) : chosen a = true := by
  apply (hg.2 a ha hn).mpr
  intro b hb _
  exact rough_coprime_earlier n a b hn hb hr

def greedyShell (chosen : Nat → Bool) (L U : Nat) : Int :=
  sumI (fun i => bit chosen (U-i)) (U-L+1)

theorem rough_count_le_greedy (chosen : Nat → Bool) (n L U : Nat)
    (hL : 0 < L) (hLU : L ≤ U) (hU : U < n) (hg : GreedyRule chosen n) :
    nestedWindow (roughFamily U) (U-L+1) (n-U) ≤ greedyShell chosen L U := by
  unfold nestedWindow greedyShell
  apply sum_le
  intro i hi
  have he : n-U+i = n-(U-i) := by omega
  rw [he]
  by_cases h : roughBit (U-i) (n-(U-i)) = true
  · have hs := rough_forces_greedy chosen n (U-i) hg (by omega) (by omega) h
    simp [roughFamily, bit, h, hs]
  · have hf := Bool.eq_false_iff.mpr h
    have hb := (bit_bounds chosen (U-i)).1
    simpa [roughFamily, bit, hf] using hb

/-- Full finite implication from actual local single/pair arithmetic to
the greedy shell count at the very same endpoint n=U+B+t. -/
theorem same_endpoint_greedy_count (L U B N r : Nat) (k : Int)
    (hL : 0 < L) (hLU : L ≤ U) (hB : 0 < B)
    (hcert : 3*((N : Int)*k*(k+1)-
      2*k*firstCounts (roughFamily U) (U-L+1) B N+
      2*pairCounts (roughFamily U) (U-L+1) B N) <
      (r : Int)*((r : Int)+1)*((r : Int)+2)) :
    ∀ t, t+r < N → ∀ chosen, GreedyRule chosen (U+B+t) →
      k-(r : Int) < greedyShell chosen L U := by
  intro t ht chosen hg
  have hh := nested_count_lower (roughFamily U) (U-L+1) B N r k
    (rough_family_nested U) hcert t ht
  have hc := rough_count_le_greedy chosen (U+B+t) L U hL hLU (by omega) hg
  rw [show U+B+t-U = B+t by omega] at hc
  omega

/-- A factor-cover wheel contains a nontrivial divisor of every d<=U.
The squarefree full prime wheel is an instance. -/
def FactorCover (P U : Nat) : Prop :=
  ∀ d, 2 ≤ d → d ≤ U → ∃ q, 2 ≤ q ∧ q ≤ d ∧ q ∣ d ∧ q ∣ P

theorem plateau_offset_zero (P U a r : Nat) (hP : U < P)
    (hc : FactorCover P U) (ha : a ≤ U) (hr : r+2 ≤ a) :
    roughBit a (P+r-a) = false := by
  obtain ⟨q,hq,hqd,hdiv,hp⟩ := hc (a-r) (by omega) (by omega)
  have hd := Nat.dvd_sub hp hdiv
  rw [show P-(a-r) = P+r-a by omega] at hd
  by_cases h : roughBit a (P+r-a) = true
  · exact False.elim ((rough_spec _ _).mp h q hq (by omega) hd)
  · exact Bool.eq_false_iff.mpr h

/-- Every early residue r<=L-2 kills the entire fully activated shell. -/
theorem zero_plateau (P L U r : Nat) (hP : U < P) (hc : FactorCover P U)
    (hLU : L ≤ U) (hr : r+2 ≤ L) :
    nestedWindow (roughFamily U) (U-L+1) (P+r-U) = 0 := by
  unfold nestedWindow
  calc
    _ = sumI (fun _ => (0 : Int)) (U-L+1) := by
      apply sum_congr
      intro i hi
      rw [show P+r-U+i = P+r-(U-i) by omega]
      have hh := plateau_offset_zero P U (U-i) r hP hc (by omega) (by omega)
      simp [bit, roughFamily, hh]
    _ = 0 := sum_zero _

/-- A small divisor M of the wheel cannot fix the full-period barrier:
every residue fiber contains a genuine integer zero endpoint. -/
theorem every_small_fiber_has_zero (P L U M r : Nat)
    (hP : U < P) (hc : FactorCover P U) (hLU : L ≤ U)
    (hM : M ∣ P) (hML : M < L) (hr : r < M) :
    ∃ n, U < n ∧ n % M = r ∧
      nestedWindow (roughFamily U) (U-L+1) (n-U) = 0 := by
  refine ⟨P+r, by omega, ?_, zero_plateau P L U r hP hc hLU (by omega)⟩
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hM, Nat.zero_add,
    Nat.mod_mod, Nat.mod_eq_of_lt hr]

#print axioms local_low_cone
#print axioms local_interval_lower
#print axioms first_moment_counts
#print axioms second_moment_counts
#print axioms interval_defect_counts
#print axioms nested_count_lower
#print axioms rough_spec
#print axioms rough_family_nested
#print axioms rough_coprime_earlier
#print axioms rough_count_le_greedy
#print axioms same_endpoint_greedy_count
#print axioms zero_plateau
#print axioms every_small_fiber_has_zero

/-- Exact count data for the actual square-height interval, including
two genuine guard endpoints at the right. -/
set_option maxRecDepth 100000 in
theorem square19_local_moments :
    firstCounts (roughFamily 19) 10 343 41 = 90 ∧
      pairCounts (roughFamily 19) 10 343 41 = 60 := by
  decide +kernel

/-- The scalar root-defect test is exactly at its failure boundary,
whereas the localized one-sided cone certifies the entire height shell. -/
theorem square19_greedy_shell (chosen : Nat → Bool) (n : Nat)
    (hnlo : 361 < n) (hnhi : n ≤ 400) (hg : GreedyRule chosen n) :
    0 < greedyShell chosen 10 19 := by
  have hc : 3*((41 : Int)*2*(2+1)-
      2*2*firstCounts (roughFamily 19) 10 343 41+
      2*pairCounts (roughFamily 19) 10 343 41) <
      (2 : Int)*(2+1)*(2+2) := by
    rw [square19_local_moments.1, square19_local_moments.2]
    decide
  have hh := same_endpoint_greedy_count 10 19 343 41 2 2
    (by decide) (by decide) (by decide) hc (n-362) (by omega) chosen
  rw [show 19+343+(n-362) = n by omega] at hh
  have h := hh hg
  change (2 : Int)-2 < greedyShell chosen 10 19 at h
  omega

#print axioms square19_local_moments
#print axioms square19_greedy_shell

end Erdos460.LocalBridge
