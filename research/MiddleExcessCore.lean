/- Erdős 460 — middle-band excess lemma: finite decomposition core.

   Target (PR #43, Middle.md): n = P(Y) primorial, anchored greedy
   offsets, M(Y) = sum of 1/a over selected middle owners Y < a <= D,
   D = floor(sqrt(n-1)).  For a witness assignment, H_a is the sum of
   1/p over distinct qualifying assigned primes p at owner a
   (p/Y^2 <= a < d <= p^((log2 log2 p)^4) for some assigned use d).
   Written prefix-cover lower bound: sum_a H_a >= c log Y.
   Proposed sufficient excess lemma: some assignment has
     sum_a max(H_a - sqrt(log Y)/a, 0) = o(log Y),
   which with transfer would force M(Y) >> sqrt(log Y).
   This is FALSE (written delay obstruction, DelayObstruction.md
   at PR #43 head 82acd0e): E(T) >= c log Y for T <= b log Y,
   every assignment, through delayed acquisition alone.

   This file certifies only the finite algebra of the attack, with
   T = K^2 (so K = (log Y)^(1/4) at the target scale):
   (1) transfer: total prime mass <= T * owner weight + total excess;
   (2) excess splits into heavy-delay prime mass (a > K*p) plus
       light-prime excess, pointwise and summed over owners;
   (3) an owner with at most K light primes (delay a <= K*p) has
       zero light excess at allowance K^2/a (light charge);
   (4) hence total excess <= heavy-delay mass + light mass of
       high-multiplicity owners (> K light primes) — the exact
       two mechanisms that must be controlled;
   (5) product budget: a^m <= K^m * prod p_i for m light primes,
       so high multiplicity forces a^m <= K^m * n when prod p_i <= n;
   (6) exact controls: constant-1 transfer fails at one owner
       (a = 29, p = 19, excess 10/551 at T = 1); multiplicity alone
       creates excess with zero heavy mass; replicating that owner
       makes total excess arbitrarily large with zero heavy mass,
       so no purely local per-owner bound can prove the lemma —
       distinctness of primes across owners and exact-primorial
       causality are essential global inputs.
   It does NOT prove any asymptotic bound or divergence; the
   analytic cofactor-window estimate is written only.
   Core-only Lean 4.36.0: no imports. -/

namespace Erdos460Excess

/-- Reciprocal mass of a list of primes, as a rational. -/
def mass (ps : List Nat) : Rat :=
  ps.foldr (fun (p : Nat) acc => (1 : Rat) / (p : Rat) + acc) 0

theorem mass_nil : mass [] = 0 := rfl

theorem mass_cons (p : Nat) (ps : List Nat) :
    mass (p :: ps) = (1 : Rat) / p + mass ps := rfl

theorem div_nonneg_nat (x y : Nat) : (0 : Rat) ≤ x / y := by
  have h1 : (0 : Rat) ≤ x := Rat.natCast_nonneg
  have hinv : (0 : Rat) ≤ (y : Rat)⁻¹ := by
    by_cases hy : y = 0
    · simp [hy]
    · have hpos : (0 : Rat) < y := by
        have : 0 < y := Nat.pos_of_ne_zero hy
        exact_mod_cast this
      grind [Rat.inv_pos]
  exact Rat.mul_nonneg h1 hinv

theorem sq_div_nonneg_nat (K a : Nat) :
    (0 : Rat) ≤ (K : Rat) ^ 2 / a := by
  have h1 : (0 : Rat) ≤ (K : Rat) ^ 2 :=
    Rat.pow_nonneg Rat.natCast_nonneg
  have hinv : (0 : Rat) ≤ (a : Rat)⁻¹ := by
    by_cases ha : a = 0
    · simp [ha]
    · have hpos : (0 : Rat) < a := by
        have : 0 < a := Nat.pos_of_ne_zero ha
        exact_mod_cast this
      grind [Rat.inv_pos]
  exact Rat.mul_nonneg h1 hinv

theorem mass_nonneg : ∀ ps : List Nat, 0 ≤ mass ps
  | [] => by simp [mass]
  | p :: ps => by
      rw [mass_cons]
      have h2 := mass_nonneg ps
      have h1 : (0 : Rat) ≤ 1 / p := by
        have h := div_nonneg_nat 1 p
        simpa using h
      grind

/-- Excess of one owner at allowance `t` (target: `t = T / a`). -/
def excess (H t : Rat) : Rat := max (H - t) 0

theorem excess_nonneg (H t : Rat) : 0 ≤ excess H t := by
  unfold excess
  grind

theorem excess_eq_zero_of_le {H t : Rat} (h : H ≤ t) :
    excess H t = 0 := by
  unfold excess
  grind

theorem le_allowance_add_excess (H t : Rat) :
    H ≤ t + excess H t := by
  unfold excess
  grind

/-- Pointwise split: heavy mass passes through excess at most once. -/
theorem excess_split (light heavy t : Rat) (hheavy : 0 ≤ heavy) :
    excess (light + heavy) t ≤ heavy + excess light t := by
  unfold excess
  grind

/-- Per-prime light bound: delay `a ≤ K*p` gives `1/p ≤ K/a`. -/
theorem per_prime_le {K a p : Nat} (ha : 0 < a) (h : a ≤ K * p) :
    (1 : Rat) / p ≤ K / a := by
  have hp : 0 < p := by
    by_cases hp : 0 < p
    · exact hp
    · have : p = 0 := Nat.eq_zero_of_not_pos hp
      subst this
      simp at h
      omega
  have h' : (a : Rat) ≤ K * p := by exact_mod_cast h
  have hp' : (0 : Rat) < p := by exact_mod_cast hp
  have ha' : (0 : Rat) < a := by exact_mod_cast ha
  have hK : (0 : Rat) ≤ K := Rat.natCast_nonneg
  refine Rat.le_of_mul_le_mul_right ?_ (Rat.mul_pos ha' hp')
  have e1 : (1 : Rat) / p * ((a : Rat) * p) = a := by
    have hpne : (p : Rat) ≠ 0 := by
      intro hcon
      rw [hcon] at hp'
      exact Rat.lt_irrefl hp'
    grind [Rat.mul_comm, Rat.mul_assoc]
  have e2 : (K : Rat) / a * ((a : Rat) * p) = K * p := by
    have hane : (a : Rat) ≠ 0 := by
      intro hcon
      rw [hcon] at ha'
      exact Rat.lt_irrefl ha'
    grind [Rat.mul_comm, Rat.mul_assoc]
  rw [e1, e2]
  exact h'

/-- Mass of light primes is at most `length * K / a`. -/
theorem mass_le_length_mul :
    ∀ (K a : Nat) (ps : List Nat), 0 < a →
      (∀ p ∈ ps, a ≤ K * p) →
      mass ps ≤ ps.length * (K / a)
  | _, _, [], _, _ => by simp [mass]
  | K, a, p :: ps, ha, hdelay => by
      rw [mass_cons]
      have hhead : (1 : Rat) / p ≤ K / a :=
        per_prime_le ha (hdelay p (by simp))
      have htail := mass_le_length_mul K a ps ha
        (fun q hq => hdelay q (by simp [hq]))
      have hlen : ((p :: ps).length : Rat) = ps.length + 1 := by
        simp
      rw [hlen]
      have hKa : (0 : Rat) ≤ K / a := div_nonneg_nat K a
      grind [Rat.add_mul, Rat.mul_add]

/-- Light charge: at most `K` light primes give mass `≤ K^2 / a`. -/
theorem light_charge {K a : Nat} {ps : List Nat} (ha : 0 < a)
    (hlen : ps.length ≤ K) (hdelay : ∀ p ∈ ps, a ≤ K * p) :
    mass ps ≤ (K : Rat) ^ 2 / a := by
  have h1 := mass_le_length_mul K a ps ha hdelay
  have hlen' : (ps.length : Rat) ≤ K := by exact_mod_cast hlen
  have hKa : (0 : Rat) ≤ K / a := div_nonneg_nat K a
  have h2 : (ps.length : Rat) * (K / a) ≤ K * (K / a) :=
    Rat.mul_le_mul_of_nonneg_right hlen' hKa
  have h3 : (K : Rat) * (K / a) = (K : Rat) ^ 2 / a := by
    grind [Rat.pow_succ, Rat.mul_comm, Rat.mul_assoc]
  grind

/-- Light primes of an owner: delay at most `K`. -/
def lightPrimes (K a : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p => decide (a ≤ K * p))

/-- Heavy-delay primes of an owner: delay exceeding `K`. -/
def heavyPrimes (K a : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p => decide (¬ a ≤ K * p))

theorem mass_light_add_heavy :
    ∀ (K a : Nat) (ps : List Nat),
      mass ps = mass (lightPrimes K a ps) + mass (heavyPrimes K a ps)
  | _, _, [] => by simp [mass, lightPrimes, heavyPrimes]; grind
  | K, a, p :: ps => by
      have ih := mass_light_add_heavy K a ps
      by_cases h : a ≤ K * p
      · have h1 : lightPrimes K a (p :: ps) =
            p :: lightPrimes K a ps := by
          simp [lightPrimes, h]
        have h2 : heavyPrimes K a (p :: ps) =
            heavyPrimes K a ps := by
          simp [heavyPrimes, h]
        rw [mass_cons, h1, h2, mass_cons]
        grind
      · have h1 : lightPrimes K a (p :: ps) =
            lightPrimes K a ps := by
          simp [lightPrimes, h]
        have h2 : heavyPrimes K a (p :: ps) =
            p :: heavyPrimes K a ps := by
          have h' : K * p < a := Nat.lt_of_not_ge h
          simp [heavyPrimes, h']
        rw [mass_cons, h1, h2, mass_cons]
        grind

theorem light_delay {K a p : Nat} {ps : List Nat}
    (hp : p ∈ lightPrimes K a ps) : a ≤ K * p := by
  simp [lightPrimes] at hp
  exact hp.2

/-- Owner dichotomy: excess at allowance `K^2/a` is at most the
    heavy-delay mass, plus the light mass only when the owner has
    more than `K` light primes (high multiplicity). -/
theorem owner_excess_le {K a : Nat} {ps : List Nat} (ha : 0 < a) :
    excess (mass ps) ((K : Rat) ^ 2 / a) ≤
      mass (heavyPrimes K a ps) +
        (if (lightPrimes K a ps).length ≤ K then 0
         else mass (lightPrimes K a ps)) := by
  rw [mass_light_add_heavy K a ps]
  have hsplit := excess_split (mass (lightPrimes K a ps))
    (mass (heavyPrimes K a ps)) ((K : Rat) ^ 2 / a)
    (mass_nonneg _)
  by_cases hlen : (lightPrimes K a ps).length ≤ K
  · rw [ite_eq_left hlen]
    have hlight : mass (lightPrimes K a ps) ≤ (K : Rat) ^ 2 / a :=
      light_charge ha hlen (fun p hp => light_delay hp)
    have hzero : excess (mass (lightPrimes K a ps))
        ((K : Rat) ^ 2 / a) = 0 :=
      excess_eq_zero_of_le hlight
    grind
  · rw [ite_eq_right hlen]
    have hexcess : excess (mass (lightPrimes K a ps))
        ((K : Rat) ^ 2 / a) ≤ mass (lightPrimes K a ps) := by
      unfold excess
      have hnn := mass_nonneg (lightPrimes K a ps)
      have hallow : (0 : Rat) ≤ (K : Rat) ^ 2 / a :=
        sq_div_nonneg_nat K a
      grind
    grind

/-- Owners as `(offset, assigned primes)` pairs. -/
abbrev Owner := Nat × List Nat

def totalExcess (K : Nat) : List Owner → Rat
  | [] => 0
  | (a, ps) :: owners =>
      excess (mass ps) ((K : Rat) ^ 2 / a) + totalExcess K owners

def totalHeavy (K : Nat) : List Owner → Rat
  | [] => 0
  | (a, ps) :: owners =>
      mass (heavyPrimes K a ps) + totalHeavy K owners

def totalHighMultLight (K : Nat) : List Owner → Rat
  | [] => 0
  | (a, ps) :: owners =>
      (if (lightPrimes K a ps).length ≤ K then 0
       else mass (lightPrimes K a ps)) +
        totalHighMultLight K owners

/-- Summed dichotomy: total excess is controlled by heavy-delay
    mass plus high-multiplicity light mass.  Nothing else. -/
theorem total_excess_le :
    ∀ (K : Nat) (owners : List Owner),
      (∀ o ∈ owners, 0 < o.1) →
      totalExcess K owners ≤
        totalHeavy K owners + totalHighMultLight K owners
  | _, [], _ => by simp [totalExcess, totalHeavy, totalHighMultLight]; grind
  | K, (a, ps) :: owners, hpos => by
      have ha : 0 < a := hpos (a, ps) (by simp)
      have hhead := owner_excess_le (K := K) (a := a) (ps := ps) ha
      have htail := total_excess_le K owners
        (fun o ho => hpos o (by simp [ho]))
      simp only [totalExcess, totalHeavy, totalHighMultLight]
      grind

def totalMass : List Owner → Rat
  | [] => 0
  | (_, ps) :: owners => mass ps + totalMass owners

def totalWeight : List Owner → Rat
  | [] => 0
  | (a, _) :: owners => (1 : Rat) / a + totalWeight owners

/-- Transfer: total prime mass `≤ K^2 * owner weight + excess`.
    With `K^2 = sqrt(log Y)` this is the finite form of the
    implication "excess `o(log Y)` + mass `≥ c log Y`
    forces `M(Y) >> sqrt(log Y)`". -/
theorem transfer :
    ∀ (K : Nat) (owners : List Owner),
      totalMass owners ≤
        (K : Rat) ^ 2 * totalWeight owners + totalExcess K owners
  | _, [] => by simp [totalMass, totalWeight, totalExcess]; grind
  | K, (a, ps) :: owners => by
      have htail := transfer K owners
      have hhead := le_allowance_add_excess (mass ps)
        ((K : Rat) ^ 2 / a)
      simp only [totalMass, totalWeight, totalExcess]
      have hallow : (K : Rat) ^ 2 * (1 / a) = (K : Rat) ^ 2 / a := by
        grind
      grind [Rat.mul_add]

/-- Product budget for light primes: `a^m ≤ K^m * prod p_i`. -/
theorem product_budget :
    ∀ (K a : Nat) (ps : List Nat),
      (∀ p ∈ ps, a ≤ K * p) →
      a ^ ps.length ≤ K ^ ps.length * ps.prod
  | _, _, [], _ => by simp
  | K, a, p :: ps, hdelay => by
      have hhead : a ≤ K * p := hdelay p (by simp)
      have htail := product_budget K a ps
        (fun q hq => hdelay q (by simp [hq]))
      simp only [List.length_cons, List.prod_cons, Nat.pow_succ]
      calc a ^ ps.length * a
          ≤ (K ^ ps.length * ps.prod) * (K * p) :=
            Nat.mul_le_mul htail hhead
        _ = K ^ ps.length * K * (p * ps.prod) := by ac_rfl

/-- High multiplicity is expensive in height: if the assigned
    primes divide a mark `< n` (so `prod ps ≤ n`), then
    `a^m ≤ K^m * n`. -/
theorem product_budget_of_prod_le {K a n : Nat} {ps : List Nat}
    (hdelay : ∀ p ∈ ps, a ≤ K * p) (hprod : ps.prod ≤ n) :
    a ^ ps.length ≤ K ^ ps.length * n :=
  Nat.le_trans (product_budget K a ps hdelay)
    (Nat.mul_le_mul_left _ hprod)

/-! ## Exact controls -/

/-- Falsifier: constant-1 transfer fails at a single owner.
    `a = 29`, `p = 19` (the `Y = 13` example): excess at `T = 1`
    is exactly `10/551 > 0`. -/
theorem control_delay_excess :
    excess (mass [19]) ((1 : Rat) ^ 2 / 29) = 10 / 551 := by
  simp [excess, mass]
  grind

/-- Positive control: two light primes at `K = 2`, `a = 29`
    stay within allowance `4/29`; excess is zero. -/
theorem control_light_zero :
    excess (mass [17, 19]) ((2 : Rat) ^ 2 / 29) = 0 := by
  simp [excess, mass]
  grind

/-- Falsifier: multiplicity alone creates excess with zero
    heavy-delay mass.  `K = 2`, `a = 29`, four light primes. -/
theorem control_multiplicity_excess :
    0 < excess (mass [17, 19, 23, 29]) ((2 : Rat) ^ 2 / 29) ∧
    heavyPrimes 2 29 [17, 19, 23, 29] = [] := by
  constructor
  · have b1 : (1 : Rat) / 20 < 1 / 17 := by grind
    have b2 : (1 : Rat) / 20 < 1 / 19 := by grind
    have b3 : (1 : Rat) / 25 < 1 / 23 := by grind
    have b4 : (4 : Rat) / 29 < 1 / 20 + 1 / 20 + 1 / 25 := by
      grind
    have h2 : mass [17, 19, 23, 29] =
        (1 / 17 + 1 / 19 + 1 / 23) + 1 / 29 := by
      simp [mass]
      grind
    have h3 : (0 : Rat) < 1 / 29 := by grind
    have h4 : (2 : Rat) ^ 2 / 29 = 4 / 29 := by grind
    unfold excess
    rw [h2, h4]
    generalize (1 : Rat) / 17 = x at b1 ⊢
    generalize (1 : Rat) / 19 = y at b2 ⊢
    generalize (1 : Rat) / 23 = z at b3 ⊢
    generalize (1 : Rat) / 29 = w at h3 ⊢
    grind
  · simp [heavyPrimes]

/-- Boundary control: delay exactly `K` is light, with equality
    in the per-prime bound. -/
theorem control_boundary_delay :
    (1 : Rat) / 19 = 2 / 38 ∧ 38 ≤ 2 * 19 := by
  constructor <;> grind

/-- Sharpness / local no-go: replicating the multiplicity owner
    makes total excess grow linearly with zero heavy mass.
    Hence the excess lemma cannot follow from per-owner data
    (delay, multiplicity, product budget) alone; distinctness
    of primes across owners and exact-primorial causality are
    essential.  (Replication reuses the same primes, which the
    actual assignment forbids — that is precisely the point.) -/
theorem replicate_excess :
    ∀ m : Nat,
      totalExcess 2 (List.replicate m (29, [17, 19, 23, 29])) =
        m * excess (mass [17, 19, 23, 29]) ((2 : Rat) ^ 2 / 29) ∧
      totalHeavy 2 (List.replicate m (29, [17, 19, 23, 29])) = 0
  | 0 => by simp [totalExcess, totalHeavy]
  | m + 1 => by
      have ih := replicate_excess m
      simp only [List.replicate_succ, totalExcess, totalHeavy]
      have hheavy : heavyPrimes 2 29 [17, 19, 23, 29] = [] := by
        simp [heavyPrimes]
      rw [hheavy, mass_nil]
      constructor
      · rw [ih.1]
        have hcast : ((m + 1 : Nat) : Rat) = m + 1 := by
          simp
        rw [hcast]
        grind [Rat.add_mul, Rat.mul_add]
      · grind [ih.2]

#print axioms excess_split
#print axioms light_charge
#print axioms owner_excess_le
#print axioms total_excess_le
#print axioms transfer
#print axioms product_budget
#print axioms control_delay_excess
#print axioms control_multiplicity_excess
#print axioms replicate_excess

/-! ## Missed-window excess (finite core of the delay obstruction)

    If an owner's fibre contains a prime missed by the cofactor
    window at level `J = 2T` (delay `a > 2T*p`), then the whole
    fibre charge is at most twice its excess at allowance `T/a`.
    Summing: total mass `<=` early-fibre mass `+ 2 * total excess`.
    The analytic input that early-fibre mass is `O(J+1)` is written
    mathematics (cofactor sieve over primes), not proved here. -/

theorem missed_owner_charge_le_two_excess {T a p : Nat}
    {ps : List Nat} (ha : 0 < a) (hppos : 0 < p) (hp : p ∈ ps)
    (hmissed : 2 * T * p < a) :
    mass ps ≤ 2 * excess (mass ps) ((T : Rat) / a) := by
  have hmem : (1 : Rat) / p ≤ mass ps := by
    induction ps with
    | nil => simp at hp
    | cons q qs ih =>
        rw [mass_cons]
        by_cases hq : q = p
        · subst hq
          have hnn := mass_nonneg qs
          grind
        · have hp' : p ∈ qs := by
            simp at hp
            rcases hp with rfl | hp'
            · exact absurd rfl hq
            · exact hp'
          have ih' := ih hp'
          have hnn : (0 : Rat) ≤ 1 / q := by
            have h := div_nonneg_nat 1 q
            simpa using h
          grind
  have hdelay : 2 * (T : Rat) / a < 1 / p := by
    have h' : 2 * (T : Rat) * p < a := by exact_mod_cast hmissed
    have hp' : (0 : Rat) < p := by exact_mod_cast hppos
    have ha' : (0 : Rat) < a := by exact_mod_cast ha
    have hT : (0 : Rat) ≤ T := Rat.natCast_nonneg
    refine Rat.lt_of_mul_lt_mul_right ?_ (Rat.le_of_lt (Rat.mul_pos ha' hp'))
    have e1 : 2 * (T : Rat) / a * ((a : Rat) * p) = 2 * T * p := by
      have hane : (a : Rat) ≠ 0 := by
        intro hcon
        rw [hcon] at ha'
        exact Rat.lt_irrefl ha'
      grind [Rat.mul_comm, Rat.mul_assoc]
    have e2 : (1 : Rat) / p * ((a : Rat) * p) = a := by
      have hpne : (p : Rat) ≠ 0 := by
        intro hcon
        rw [hcon] at hp'
        exact Rat.lt_irrefl hp'
      grind [Rat.mul_comm, Rat.mul_assoc]
    rw [e1, e2]
    exact h'
  unfold excess
  grind

/-- Early-fibre mass: owners whose every assigned prime has
    delay at most `2T`. -/
def earlyMass (T : Nat) : List Owner → Rat
  | [] => 0
  | (a, ps) :: owners =>
      (if ∀ p ∈ ps, a ≤ 2 * T * p then mass ps else 0) +
        earlyMass T owners

def totalExcessT (T : Nat) : List Owner → Rat
  | [] => 0
  | (a, ps) :: owners =>
      excess (mass ps) ((T : Rat) / a) + totalExcessT T owners

/-- Finite summation step of the delay obstruction:
    `totalMass <= earlyMass + 2 * totalExcessT`.  Combined with a
    written early-mass bound `O(T+1)` and a written total-mass
    lower bound `c log Y`, excess at threshold `T` is forced to
    be `>> log Y` for `T <= b log Y`. -/
theorem total_mass_le_early_add_two_excess :
    ∀ (T : Nat) (owners : List Owner),
      (∀ o ∈ owners, 0 < o.1) →
      (∀ o ∈ owners, ∀ p ∈ o.2, 0 < p) →
      totalMass owners ≤
        earlyMass T owners + 2 * totalExcessT T owners
  | _, [], _, _ => by
      simp [totalMass, earlyMass, totalExcessT]
      grind
  | T, (a, ps) :: owners, hpos, hprime => by
      have ha : 0 < a := hpos (a, ps) (by simp)
      have htail := total_mass_le_early_add_two_excess T owners
        (fun o ho => hpos o (by simp [ho]))
        (fun o ho => hprime o (by simp [ho]))
      simp only [totalMass, earlyMass, totalExcessT]
      by_cases hmissed_exists : ∃ p ∈ ps, 2 * T * p < a
      · obtain ⟨p, hp, hmissed'⟩ := hmissed_exists
        have hearly : ¬ ∀ p ∈ ps, a ≤ 2 * T * p := by
          intro hall
          have := hall p hp
          omega
        rw [ite_eq_right hearly]
        have hppos : 0 < p := hprime (a, ps) (by simp) p hp
        have hhead := missed_owner_charge_le_two_excess
          (T := T) (a := a) (p := p) (ps := ps) ha hppos hp hmissed'
        grind
      · have hearly : ∀ p ∈ ps, a ≤ 2 * T * p := by
          intro p hp
          by_cases h : a ≤ 2 * T * p
          · exact h
          · exact absurd ⟨p, hp, Nat.lt_of_not_ge h⟩ hmissed_exists
        rw [ite_eq_left hearly]
        have hnn := excess_nonneg (mass ps) ((T : Rat) / a)
        grind

#print axioms missed_owner_charge_le_two_excess
#print axioms total_mass_le_early_add_two_excess

end Erdos460Excess
