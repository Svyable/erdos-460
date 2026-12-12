import Init

/-! Finite arithmetic for the delay-band bound.
All weights are nonnegative scaled naturals. The actual prime-window
sieve and real/logarithmic scale translation are separate written inputs. -/
namespace Erdos460CreditCeiling

def mass (w : Nat → Nat) (xs : List Nat) : Nat := (xs.map w).sum

/-- Splitting an owner's credit into per-prime clipped credits is an
upper bound, even when several prime weights are below the same cap. -/
theorem min_sum_le_sum_min (w : Nat → Nat) (cap : Nat) (xs : List Nat) :
    min (mass w xs) cap ≤ mass (fun p => min (w p) cap) xs := by
  induction xs with
  | nil => simp [mass]
  | cons p ps ih =>
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- A delay band whose prime mass grows at most linearly in the delay
scale pays at most a constant scaled tariff, after clipping. -/
theorem band_credit_bound (L T C s gross credit : Nat)
    (hs : 0 < s)
    (hclip : s * credit ≤ T * gross)
    (hgross : L * gross ≤ C * s) :
    L * credit ≤ T * C := by
  have h1 := Nat.mul_le_mul_left L hclip
  have h2 := Nat.mul_le_mul_left T hgross
  rw [← Nat.mul_assoc L s credit, Nat.mul_comm L s, Nat.mul_assoc,
      ← Nat.mul_assoc L T gross, Nat.mul_comm L T, Nat.mul_assoc] at h1
  rw [← Nat.mul_assoc T C s, Nat.mul_comm (T*C) s] at h2
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) hs

/-- Summing over delay bands, not over owner identities, yields the
number-of-bands logarithmic loss. -/
theorem delay_band_sum (L T C : Nat) (bands : List Nat)
    (scale gross credit : Nat → Nat)
    (h : ∀ i ∈ bands, 0 < scale i ∧
      scale i * credit i ≤ T * gross i ∧
      L * gross i ≤ C * scale i) :
    L * mass credit bands ≤ bands.length * (T*C) := by
  induction bands with
  | nil => simp [mass]
  | cons i rest ih =>
    obtain ⟨hs,hc,hg⟩ := h i (by simp)
    have hi := band_credit_bound L T C (scale i) (gross i) (credit i) hs hc hg
    have hr := ih (fun j hj => h j (by simp [hj]))
    simp only [mass, List.map_cons, List.sum_cons, List.length_cons,
      Nat.mul_add, Nat.add_mul, Nat.one_mul] at hr ⊢
    omega

/-- Small-prime leakage: one distinct prime per summand, with all
owners above the threshold. The caller supplies the count bound. -/
theorem small_prime_leakage (w : Nat → Nat) (xs : List Nat)
    (H cap : Nat) (hcount : xs.length ≤ H)
    (hcap : ∀ p ∈ xs, w p ≤ cap) :
    mass w xs ≤ H*cap := by
  have h : mass w xs ≤ xs.length*cap := by
    induction xs with
    | nil => simp [mass]
    | cons p ps ih =>
      have hp := hcap p (by simp)
      have ht := ih (Nat.le_trans (Nat.le_succ _) hcount) (fun q hq => hcap q (by simp [hq]))
      simp only [mass, List.map_cons, List.sum_cons, List.length_cons,
        Nat.add_mul, Nat.one_mul] at ht ⊢
      omega
  exact Nat.le_trans h (Nat.mul_le_mul_right cap hcount)

/-- All early, intermediate, and terminal contributions use the same
scaling L and the same underlying disjoint prime ledger. -/
theorem assemble (L T C early tail : Nat) (bands : List Nat)
    (scale gross credit : Nat → Nat)
    (he : L*early ≤ T*C)
    (ht : L*tail ≤ T*C)
    (h : ∀ i ∈ bands, 0 < scale i ∧
      scale i * credit i ≤ T * gross i ∧
      L * gross i ≤ C * scale i) :
    L*(early + mass credit bands + tail) ≤ (bands.length+2)*(T*C) := by
  have hb := delay_band_sum L T C bands scale gross credit h
  simp only [Nat.mul_add, Nat.add_mul]
  rw [show 2*(T*C) = T*C+T*C by omega]
  omega

#print axioms min_sum_le_sum_min
#print axioms band_credit_bound
#print axioms delay_band_sum
#print axioms small_prime_leakage
#print axioms assemble
end Erdos460CreditCeiling
