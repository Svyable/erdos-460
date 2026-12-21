import PathGapBudget

namespace Erdos460.PathGapBudget

/-- Repeated use of one coprime-to-two owner costs a full owner-sized
interval in half-gap coordinates. -/
theorem half_gap_spacing {n p i j : Nat}
    (hp : p.Coprime 2) (hn : 2 * j ≤ n) (hij : i < j)
    (hi : p ∣ n - 2 * i) (hj : p ∣ n - 2 * j) : p ≤ j - i := by
  have hd := Nat.dvd_sub hi hj
  have he : (n - 2 * i) - (n - 2 * j) = 2 * (j - i) := by omega
  rw [he] at hd
  exact Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_mul_left hd)

/-- A large odd owner has at most one positive short half-gap at a
fixed endpoint. -/
theorem short_half_gap_unique {n p H i j : Nat}
    (hp : p.Coprime 2) (hlarge : H ≤ p) (hn : 2 * H ≤ n)
    (hi0 : 0 < i) (hiH : i ≤ H) (hj0 : 0 < j) (hjH : j ≤ H)
    (hi : p ∣ n - 2 * i) (hj : p ∣ n - 2 * j) : i = j := by
  rcases (show i < j ∨ i = j ∨ j < i by omega) with h | h | h
  · have hs := half_gap_spacing hp (by omega) h hi hj
    omega
  · exact h
  · have hs := half_gap_spacing hp (by omega) h hj hi
    omega

/-- At a fixed endpoint, distinct short even-gap edges cannot reuse an
owner at least as large as the half-gap cutoff and coprime to two. -/
theorem short_edge_owner_unique {n H p t u : Nat}
    (hp : p.Coprime 2) (hlarge : H ≤ p) (hn : 2 * H ≤ n)
    (ht : p < t) (hu : p < u) (htn : t ≤ n) (hun : u ≤ n)
    (htH : t - p ≤ 2 * H) (huH : u - p ≤ 2 * H)
    (hte : (t - p) % 2 = 0) (hue : (u - p) % 2 = 0)
    (hdt : p ∣ n - t) (hdu : p ∣ n - u) : t = u := by
  have ht' := gap_dvd (Nat.le_of_lt ht) htn hdt
  have hu' := gap_dvd (Nat.le_of_lt hu) hun hdu
  rw [show t - p = 2 * ((t - p) / 2) by omega] at ht'
  rw [show u - p = 2 * ((u - p) / 2) by omega] at hu'
  have h := short_half_gap_unique hp hlarge hn
    (by omega) (by omega) (by omega) (by omega) ht' hu'
  omega

/-- The cutoff is sharp: 3 is one below 4, and two different allowed
short edges are realized at endpoint 17. -/
theorem repeats_below_cutoff :
    3 ∣ 17 - 5 ∧ 3 ∣ 17 - 11 ∧
    (5 - 3 : Nat) = 2 * 1 ∧ (11 - 3 : Nat) = 2 * 4 := by decide

#print axioms short_edge_owner_unique
#print axioms repeats_below_cutoff


/-- For distinct targets, the local spacing theorem supplies the missing
owner distinctness. Only different owners need to be checked for coprimality. -/
theorem short_owner_pairwise_of_targets {n H : Nat} (es : List Edge)
    (hn : 2 * H ≤ n)
    (h : ∀ e ∈ es, e.owner.Coprime 2 ∧ H ≤ e.owner ∧
      e.owner < e.target ∧ e.target ≤ n ∧ e.owner ∣ n - e.target ∧
      e.gap % 2 = 0 ∧ e.gap ≤ 2 * H)
    (ht : es.Pairwise (fun e f => e.target ≠ f.target))
    (hc : ∀ e ∈ es, ∀ f ∈ es, e.owner ≠ f.owner → e.owner.Coprime f.owner) :
    (es.map Edge.owner).Pairwise Nat.Coprime := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨het, hrt⟩ := List.pairwise_cons.mp ht
    simp only [List.map_cons, List.pairwise_cons]
    constructor
    · intro a ha
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
      apply hc e (by simp) f (by simp [hf])
      intro heq
      obtain ⟨hp, hl, he, hen, hd, hev, hgap⟩ := h e (by simp)
      obtain ⟨_, _, hft, hfn, hfd, hfv, hfg⟩ := h f (by simp [hf])
      have h1 : f.gap = f.target - e.owner := by simp [Edge.gap, heq]
      rw [h1] at hfv hfg
      have h2 : e.owner < f.target := heq.symm ▸ hft
      have h3 : e.owner ∣ n - f.target := heq.symm ▸ hfd
      exact het f hf (short_edge_owner_unique hp hl hn he h2 hen hfn
        hgap hfg hev hfv hd h3)
    · exact ih (fun f hf => h f (by simp [hf])) hrt
        (fun f hf g hg => hc f (by simp [hf]) g (by simp [hg]))

/-- Every owner at a fixed gap spends the SAME factor n - g, rather than
the full product over all gaps. The list may pool edges from different bands. -/
theorem gap_bucket_product_dvd {n g : Nat} (es : List Edge)
    (h : ∀ e ∈ es, e.owner ≤ e.target ∧ e.target ≤ n ∧
      e.owner ∣ n - e.target ∧ e.gap = g)
    (hc : (es.map Edge.owner).Pairwise Nat.Coprime) :
    (es.map Edge.owner).prod ∣ n - g := by
  apply prod_dvd_of_pairwise _ _ hc
  intro a ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hto, htn, hd, hg⟩ := h e he
  have hd' : e.owner ∣ n - e.gap := gap_dvd hto htn hd
  rwa [hg] at hd'

/-- All short edges in one gap bucket share the exact local size budget.
Distinct-target and odd-owner assumptions are applied before charging. -/
theorem short_gap_bucket_capacity {n g H L : Nat} (es : List Edge)
    (hn : 2 * H < n) (hg : g ≤ 2 * H)
    (h : ∀ e ∈ es, e.owner.Coprime 2 ∧ H ≤ e.owner ∧
      e.owner < e.target ∧ e.target ≤ n ∧ e.owner ∣ n - e.target ∧
      e.gap % 2 = 0 ∧ e.gap = g ∧ L ≤ e.owner)
    (ht : es.Pairwise (fun e f => e.target ≠ f.target))
    (hc : ∀ e ∈ es, ∀ f ∈ es, e.owner ≠ f.owner → e.owner.Coprime f.owner) :
    L ^ es.length ≤ n - g := by
  have ho := short_owner_pairwise_of_targets es (n := n) (H := H) (by omega)
    (fun e he => by
      obtain ⟨hp, hH, hea, heb, hed, hee, heg, _⟩ := h e he
      exact ⟨hp, hH, hea, heb, hed, hee, by simpa only [heg] using hg⟩) ht hc
  have hd := gap_bucket_product_dvd es (n := n) (g := g) (fun e he => by
    obtain ⟨_, _, hea, heb, hed, _, heg, _⟩ := h e he
    exact ⟨Nat.le_of_lt hea, heb, hed, heg⟩) ho
  have hl := pow_length_le_prod L (es.map Edge.owner) (fun a ha => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact (h e he).2.2.2.2.2.2.2)
  simpa only [List.length_map] using Nat.le_trans hl (Nat.le_of_dvd (by omega) hd)

-- Two distinct owners actually exhaust a single bucket at n = 17, g = 2.
example : (([⟨3, 5⟩, ⟨5, 7⟩] : List Edge).map Edge.owner).prod = 17 - 2 := by decide
-- A global divisor need not be available in the chosen local bucket.
example : 13 ∣ parityBudget 17 2 ∧ ¬ 13 ∣ (17 - 2 : Nat) := by decide

#print axioms short_owner_pairwise_of_targets
#print axioms gap_bucket_product_dvd
#print axioms short_gap_bucket_capacity


/-- An actual least-divisor owner has only two regimes. A composite
translated target spends at least p squared; otherwise it is p itself. -/
theorem least_owner_square_or_reflection {n p t : Nat}
    (hp : 1 < p) (ht : p < t) (htn : t < n) (hd : p ∣ n - t)
    (hmin : ∀ q : Nat, 1 < q → q ∣ n - t → p ≤ q) :
    n = p + t ∨ p * (p + 1) ≤ n - (t - p) := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 < k := by
    by_cases hz : k = 0
    · simp only [hz, Nat.mul_zero] at hk
      omega
    · omega
  by_cases h1 : k = 1
  · left
    simp only [h1, Nat.mul_one] at hk
    omega
  · right
    have hdiv : k ∣ n - t := ⟨p, by rw [hk, Nat.mul_comm]⟩
    have hpk := hmin k (by omega) hdiv
    have hsum : n - (t - p) = p * k + p := by omega
    rw [hsum, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left p hpk) p

/-- Above the composite cutoff, the half-gap is an exact coordinate:
the target is in the narrow reflected window just right of the midpoint. -/
theorem large_short_owner_reflection {n p t H : Nat}
    (hp : 1 < p) (ht : p < t) (htn : t < n) (hd : p ∣ n - t)
    (hmin : ∀ q : Nat, 1 < q → q ∣ n - t → p ≤ q)
    (hlarge : n - (t - p) < p * (p + 1))
    (hshort : t - p ≤ 2 * H) :
    n = p + t ∧ n < 2 * t ∧ 2 * t ≤ n + 2 * H := by
  rcases least_owner_square_or_reflection hp ht htn hd hmin with hr | hc
  · omega
  · omega

-- A genuine composite case at the boundary: n - t = 9, owner = 3
-- and n - gap = 12 = p(p+1). The strict comparison cannot be weakened.
example : (16 : Nat) - (7 - 3) = 3 * (3 + 1) ∧ 16 ≠ 3 + 7 := by decide

#print axioms least_owner_square_or_reflection
#print axioms large_short_owner_reflection

end Erdos460.PathGapBudget
