import Lean

/-! Exact rational owner-moment transfer. No probabilistic, analytic,
sieve, or primorial-residue hypotheses are hidden in these finite inequalities. -/
namespace Erdos460.ReverseMoment

abbrev Row := Rat × Rat

def totalWeight (rs : List Row) : Rat := (rs.map Prod.fst).sum
def mass (rs : List Row) : Rat := (rs.map fun r => r.1 * r.2).sum
def moment (rs : List Row) : Rat := (rs.map fun r => r.1 * r.2 * r.2).sum

theorem sq_nonneg (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hs := Rat.mul_nonneg hn hn
    grind

theorem weight_nonneg (rs : List Row) (hw : ∀ r ∈ rs, 0 ≤ r.1) :
    0 ≤ totalWeight rs := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    have h₁ := hw r (by simp)
    have h₂ := ih (fun x hx => hw x (by simp [hx]))
    simp only [totalWeight, List.map_cons, List.sum_cons] at *
    grind

def centered (rs : List Row) (u v : Rat) : Rat :=
  (rs.map fun r => r.1 * ((u*r.2-v)*(u*r.2-v))).sum

theorem centered_nonneg (rs : List Row) (hw : ∀ r ∈ rs, 0 ≤ r.1)
    (u v : Rat) : 0 ≤ centered rs u v := by
  induction rs with
  | nil => change (0 : Rat) ≤ 0; decide
  | cons r rs ih =>
    have h₁ := Rat.mul_nonneg (hw r (by simp)) (sq_nonneg (u*r.2-v))
    have h₂ := ih (fun x hx => hw x (by simp [hx]))
    simp only [centered, List.map_cons, List.sum_cons] at *
    grind

theorem centered_expand (rs : List Row) (u v : Rat) :
    centered rs u v = u*u*moment rs - 2*u*v*mass rs + v*v*totalWeight rs := by
  induction rs with
  | nil => simp [centered, moment, mass, totalWeight]; grind
  | cons r rs ih =>
    simp only [centered, moment, mass, totalWeight, List.map_cons, List.sum_cons] at *
    rw [ih]
    grind

/-- Weighted Cauchy-Schwarz, in the exact rational form needed by the
actual reciprocal owner ledger. -/
theorem reverse_moment (rs : List Row) (hw : ∀ r ∈ rs, 0 ≤ r.1)
    (hW : 0 < totalWeight rs) :
    mass rs * mass rs ≤ totalWeight rs * moment rs := by
  have h := centered_nonneg rs hw (totalWeight rs) (mass rs)
  rw [centered_expand] at h
  have h' : 0 ≤ totalWeight rs *
      (totalWeight rs * moment rs - mass rs * mass rs) := by
    have he : totalWeight rs * totalWeight rs * moment rs -
        2 * totalWeight rs * mass rs * mass rs +
        mass rs * mass rs * totalWeight rs =
        totalWeight rs * (totalWeight rs * moment rs - mass rs * mass rs) := by grind
    rwa [← he]
  by_cases hle : mass rs * mass rs ≤ totalWeight rs * moment rs
  · exact hle
  · have hn : totalWeight rs * moment rs - mass rs * mass rs < 0 := by grind
    have hneg : totalWeight rs *
        (totalWeight rs * moment rs - mass rs * mass rs) < 0 := by
      have hh := Rat.mul_lt_mul_of_pos_left hn hW
      simpa using hh
    grind

/-- The literal strict-middle reciprocal ledger: owner offsets and the
sum of reciprocals of its distinct qualifying witness primes. -/
def ownerRow (a : Nat) (H : Rat) : Row :=
  (1 / (a : Rat), (a : Rat) * H)

theorem owner_row_exact (a : Nat) (H : Rat) (ha : a ≠ 0) :
    (ownerRow a H).1 * (ownerRow a H).2 = H ∧
    (ownerRow a H).1 * (ownerRow a H).2 * (ownerRow a H).2 =
      (a : Rat) * H * H := by
  have haR : (a : Rat) ≠ 0 := by intro hz; exact ha (by simpa using hz)
  have hi := Rat.inv_mul_cancel (a : Rat) haR
  simp only [ownerRow, Rat.div_def, Rat.one_mul]
  constructor <;> grind

/-- A bound on the total owner weight forces a lower bound on the second
moment, not merely the existence of a heavy individual owner. -/
theorem bounded_weight_forces_moment (rs : List Row)
    (hw : ∀ r ∈ rs, 0 ≤ r.1) (hW : 0 < totalWeight rs)
    (hC : totalWeight rs ≤ C) (hM : 0 ≤ moment rs)
    (hL : 0 ≤ L) (hH : L ≤ mass rs) :
    L*L ≤ C*moment rs := by
  have hsq : L*L ≤ mass rs * mass rs := by
    have hm : 0 ≤ mass rs := by grind
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hH hL)
      (by simpa [Rat.mul_comm] using Rat.mul_le_mul_of_nonneg_left hH hm)
  have hb := reverse_moment rs hw hW
  have hc := Rat.mul_le_mul_of_nonneg_right hC hM
  exact Rat.le_trans hsq (Rat.le_trans hb hc)

#print axioms reverse_moment
#print axioms owner_row_exact
#print axioms bounded_weight_forces_moment

/-- Witness primes are listed once per owner. The algebra remains valid
even with repetitions; actual distinctness is a separate greedy fact. -/
abbrev Owner := Nat × List Nat

def reciprocal (p : Nat) : Rat := 1 / (p : Rat)
def primeMass (ps : List Nat) : Rat := (ps.map reciprocal).sum

def diagonal (a : Nat) (ps : List Nat) : Rat :=
  (ps.map fun p => (a : Rat) * reciprocal p * reciprocal p).sum

/-- Ordered off-diagonal pairs, counted by choosing the first list
position and multiplying its cross term by two. -/
def offDiagonal (a : Nat) : List Nat → Rat
  | [] => 0
  | p :: ps => 2 * (a : Rat) * reciprocal p * primeMass ps + offDiagonal a ps

theorem prime_moment_split (a : Nat) (ps : List Nat) :
    (a : Rat) * primeMass ps * primeMass ps =
      diagonal a ps + offDiagonal a ps := by
  induction ps with
  | nil => simp [primeMass, diagonal, offDiagonal]; grind
  | cons p ps ih =>
    simp only [primeMass, diagonal, offDiagonal, List.map_cons, List.sum_cons] at *
    grind

theorem reciprocal_nonneg (p : Nat) : 0 ≤ reciprocal p := by
  simp only [reciprocal, Rat.div_def, Rat.one_mul]
  by_cases hp : p = 0
  · subst p
    grind
  · have h : 0 < (p : Rat) := Rat.natCast_pos.mpr (by omega)
    have hi := Rat.inv_pos.mpr h
    grind

/-- The diagonal contribution from near-acquired primes is paid by
K times their reciprocal mass; the off-diagonal remains exact. -/
theorem near_diagonal (a : Nat) (ps : List Nat) (K : Rat)
    (hp : ∀ p ∈ ps, p ≠ 0)
    (hn : ∀ p ∈ ps, (a : Rat) ≤ K * (p : Rat)) :
    diagonal a ps ≤ K * primeMass ps := by
  induction ps with
  | nil => simp [diagonal, primeMass]
  | cons p ps ih =>
    have h₁ := hn p (by simp)
    have h₂ := hp p (by simp)
    have hpR : (p : Rat) ≠ 0 := by intro hz; exact h₂ (by simpa using hz)
    have hq := reciprocal_nonneg p
    have hmul := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right h₁ hq) hq
    have hc : (p : Rat) * reciprocal p = 1 := by
      simp only [reciprocal, Rat.div_def, Rat.one_mul]
      exact Rat.mul_inv_cancel _ hpR
    have hpoint : (a : Rat) * reciprocal p * reciprocal p ≤ K * reciprocal p := by
      have he : K * (p : Rat) * reciprocal p * reciprocal p = K * reciprocal p := by
        grind
      rwa [he] at hmul
    have htail := ih (fun q hq => hp q (by simp [hq]))
      (fun q hq => hn q (by simp [hq]))
    simp only [diagonal, primeMass, List.map_cons, List.sum_cons] at *
    grind

def ledger (os : List Owner) : List Row :=
  os.map fun o => ownerRow o.1 (primeMass o.2)

def primeTotal (os : List Owner) : Rat := (os.map fun o => primeMass o.2).sum
def pairTotal (os : List Owner) : Rat := (os.map fun o => offDiagonal o.1 o.2).sum

theorem ledger_mass (os : List Owner) (ha : ∀ o ∈ os, o.1 ≠ 0) :
    mass (ledger os) = primeTotal os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    have h := (owner_row_exact o.1 (primeMass o.2) (ha o (by simp))).1
    have ht := ih (fun r hr => ha r (by simp [hr]))
    simp only [ledger, mass, primeTotal, List.map_cons, List.sum_cons] at *
    rw [h, ht]

theorem ledger_near_moment (os : List Owner) (K : Rat)
    (ha : ∀ o ∈ os, o.1 ≠ 0)
    (hp : ∀ o ∈ os, ∀ p ∈ o.2, p ≠ 0)
    (hn : ∀ o ∈ os, ∀ p ∈ o.2, (o.1 : Rat) ≤ K * (p : Rat)) :
    moment (ledger os) ≤ K * primeTotal os + pairTotal os := by
  induction os with
  | nil => simp [moment, ledger, primeTotal, pairTotal]; grind
  | cons o os ih =>
    have h := (owner_row_exact o.1 (primeMass o.2) (ha o (by simp))).2
    have hs := prime_moment_split o.1 o.2
    have hd := near_diagonal o.1 o.2 K (hp o (by simp)) (hn o (by simp))
    have ht := ih (fun r hr => ha r (by simp [hr]))
      (fun r hr => hp r (by simp [hr])) (fun r hr => hn r (by simp [hr]))
    simp only [ledger, moment, primeTotal, pairTotal, List.map_cons, List.sum_cons] at *
    rw [h, hs]
    grind

theorem ledger_weights_nonneg (os : List Owner) :
    ∀ r ∈ ledger os, 0 ≤ r.1 := by
  intro r hr
  unfold ledger at hr
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp hr
  exact reciprocal_nonneg o.1

/-- The exact reverse near-prime moment bridge: if actual owner
reciprocal weight is at most C and near witness-prime mass is at
least L and at most U, then the ordered pair moment J must obey
L² ≤ C(KU+J). This is the finite inequality needed for the
far-delay/off-diagonal dichotomy. -/
theorem near_pair_obligation (os : List Owner) (K C L U : Rat)
    (ha : ∀ o ∈ os, o.1 ≠ 0)
    (hp : ∀ o ∈ os, ∀ p ∈ o.2, p ≠ 0)
    (hn : ∀ o ∈ os, ∀ p ∈ o.2, (o.1 : Rat) ≤ K * (p : Rat))
    (hW : 0 < totalWeight (ledger os))
    (hC : totalWeight (ledger os) ≤ C) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hlo : L ≤ primeTotal os) (hhi : primeTotal os ≤ U) :
    L*L ≤ C * (K*U + pairTotal os) := by
  have hM : 0 ≤ moment (ledger os) := by
    have h := centered_nonneg (ledger os) (ledger_weights_nonneg os) 1 0
    rw [centered_expand] at h
    grind
  have hm := ledger_mass os ha
  have hc := bounded_weight_forces_moment (ledger os) (ledger_weights_nonneg os)
    hW hC hM hL (by rwa [hm])
  have hj := ledger_near_moment os K ha hp hn
  have hC0 : 0 ≤ C := by grind
  have hh := Rat.mul_le_mul_of_nonneg_left hj hC0
  have hu := Rat.mul_le_mul_of_nonneg_left hhi hK
  have hh' : K * primeTotal os + pairTotal os ≤ K * U + pairTotal os := by grind
  exact Rat.le_trans hc (Rat.le_trans hh (Rat.mul_le_mul_of_nonneg_left hh' hC0))

#print axioms prime_moment_split
#print axioms near_diagonal
#print axioms ledger_mass
#print axioms ledger_near_moment
#print axioms near_pair_obligation

end Erdos460.ReverseMoment
