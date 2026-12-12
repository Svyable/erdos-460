import Height

namespace ChronologicalCover

/-- Exact finite spacing lemma: a list in [A,B] with gaps ≥S
cannot contain more than 1+(B-A)/S entries.
No probabilistic or sieve hypothesis. -/
theorem spaced_band_count (A B S : Nat) (xs : List Nat)
    (hband : ∀ x ∈ xs, A ≤ x ∧ x ≤ B)
    (hgap : xs.Pairwise (fun x y => x+S ≤ y)) :
    S*(xs.length-1) ≤ B-A := by
  induction xs generalizing A with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hfirst : x+S ≤ y :=
        (List.pairwise_cons.mp hgap).1 y (by simp)
      have htail : (y::ys).Pairwise (fun a b => a+S ≤ b) :=
        (List.pairwise_cons.mp hgap).2
      have hband' : ∀ a ∈ (y::ys), y ≤ a ∧ a ≤ B := by
        intro a ha
        have hupper := (hband a (by simp [ha])).2
        rcases (by simpa using ha : a=y ∨ a∈ys) with rfl | ha
        · exact ⟨Nat.le_refl _,hupper⟩
        · have hle := (List.pairwise_cons.mp htail).1 a ha
          exact ⟨by omega,hupper⟩
      have ht := ih y hband' htail
      have hbandx := hband x (by simp)
      have hbandy := (hband y (by simp)).2
      have ht' : S*ys.length ≤ B-y := by
        simpa only [List.length_cons, Nat.add_sub_cancel] using ht
      have hgoal : S*(ys.length+1) ≤ B-A := by
        rw [Nat.mul_add]
        omega
      simpa only [List.length_cons, Nat.add_sub_cancel] using hgoal

/-- One prime-resource owner may block MANY candidates, but
at odd candidate offsets it blocks at most one every 2p steps.
This exact statement is independent of product/height capacity. -/
theorem single_prime_odd_hit_budget
    (n b D p : Nat) (hits : List Nat)
    (hbp : p ∣ n-b)
    (hcop : Nat.Coprime 2 p)
    (hmax : D < n)
    (hordered : hits.Pairwise (· < ·))
    (hvalid : ∀ d ∈ hits, b < d ∧ d ≤ D ∧ d%2=1 ∧ p ∣ n-d) :
    (2*p)*(hits.length-1) ≤ D-b := by
  apply spaced_band_count b D (2*p) hits
  · intro d hd
    have hh := hvalid d hd
    omega
  · have hgap : ∀ (xs : List Nat),
        xs.Pairwise (· < ·) →
        (∀ d ∈ xs, b < d ∧ d ≤ D ∧ d%2=1 ∧ p ∣ n-d) →
        xs.Pairwise (fun x y => x+(2*p) ≤ y) := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro horder hvalid'
        have hh := List.pairwise_cons.mp horder
        apply List.pairwise_cons.mpr
        constructor
        · intro y hy
          have hx' := hvalid' x (by simp)
          have hy' := hvalid' y (by simp [hy])
          have hspace := odd_blocker_twice_spacing n b x y p
            hcop hx'.1 (hh.1 y hy) (by omega)
            hx'.2.2.1 hy'.2.2.1 hbp hx'.2.2.2 hy'.2.2.2
          exact (Nat.le_sub_iff_add_le' (Nat.le_of_lt (hh.1 y hy))).mp hspace
        · apply ih hh.2
          intro d hd
          exact hvalid' d (by simp [hd])
    exact hgap hits hordered hvalid

/-- Converts one-prime spacing into a cardinality bound with a
common lower factor Q, allowing the owner prime p to vary. -/
theorem single_prime_length_at_most
    (n b D Q p : Nat) (hits : List Nat)
    (hQ : 0 < Q) (hmin : Q ≤ p)
    (hbp : p ∣ n-b)
    (hcop : Nat.Coprime 2 p)
    (hmax : D < n)
    (hordered : hits.Pairwise (· < ·))
    (hvalid : ∀ d ∈ hits, b < d ∧ d ≤ D ∧ d%2=1 ∧ p ∣ n-d) :
    hits.length ≤ 1 + (D-b)/(2*Q) := by
  have hspace := single_prime_odd_hit_budget n b D p hits
    hbp hcop hmax hordered hvalid
  have hmul : 2*Q ≤ 2*p := Nat.mul_le_mul_left 2 hmin
  have hpart : (2*Q)*(hits.length-1) ≤ D-b := by
    have hle := Nat.mul_le_mul_right (hits.length-1) hmul
    omega
  have hqpos : 0 < 2*Q := by omega
  have hdiv : hits.length-1 ≤ (D-b)/(2*Q) :=
    (Nat.le_div_iff_mul_le hqpos).mpr (by simpa [Nat.mul_comm] using hpart)
  omega

private theorem sum_length_upper {α : Type} (xs : List α)
    (f : α → List Nat) (B : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ B) :
    (xs.map fun x => (f x).length).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- The requested JOINT owner budget: each factor p≥Q can block
several odd offsets, but a fixed owner holds fewer than R pairwise-
coprime factors when Q^R>n. The total number of (factor,blocked
candidate) incidences obeys the product × spacing bound.

Unlike merely bounding distinct blocked candidates, incidences count
repeat blocking explicitly, making the inequality safe for later
reciprocal-charge estimates. -/
theorem owner_aggregate_odd_incidence_budget
    (n b D Q R : Nat) (owners : List (Nat × List Nat))
    (_hb : b ∈ CausalCut.Anchored n)
    (hbn : b < n) (hmax : D < n)
    (hQ : 0 < Q) (hheight : n < Q^R)
    (hpair : (owners.map Prod.fst).Pairwise Nat.Coprime)
    (hresources : ∀ z ∈ owners,
      Q ≤ z.1 ∧ z.1 ∣ n-b ∧ Nat.Coprime 2 z.1 ∧
      z.2.Pairwise (· < ·) ∧
      (∀ d ∈ z.2, b < d ∧ d ≤ D ∧ d%2=1 ∧ z.1 ∣ n-d)) :
    (owners.map fun z => z.2.length).sum ≤
      (R-1)*(1+(D-b)/(2*Q)) := by
  have hcapacity : (owners.map Prod.fst).length < R :=
    PrimeCapacity.single_owner_capacity n b Q R
      (owners.map Prod.fst) hbn hQ hheight hpair
      (by
        intro p hp
        obtain ⟨z,hz,hzp⟩ := List.mem_map.mp hp
        simpa [←hzp] using (hresources z hz).2.1)
      (by
        intro p hp
        obtain ⟨z,hz,hzp⟩ := List.mem_map.mp hp
        simpa [hzp] using (hresources z hz).1)
  have hlength : owners.length ≤ R-1 := by
    have hlen : owners.length < R := by
      simpa only [List.length_map] using hcapacity
    omega
  have hsum : (owners.map fun z => z.2.length).sum ≤
      owners.length*(1+(D-b)/(2*Q)) := by
    apply sum_length_upper owners Prod.snd
    intro z hz
    obtain ⟨hq,hp,hcop,hordered,hvalid⟩ := hresources z hz
    exact single_prime_length_at_most n b D Q z.1 z.2
      hQ hq hp hcop hmax hordered hvalid
  exact Nat.le_trans hsum
    (Nat.mul_le_mul_right _ hlength)

/-- Finite positive control for the exact 19-primorial:
owner offset 31 supports TWO DIFFERENT blocking factors 29,59,
whose product fits into the one owner translate. The arithmetic
assertion intentionally does not claim that the full n≈10^7
scanning computation has been evaluated by the Lean kernel. -/
theorem nineteen_primorial_two_resources :
    CausalCut.primorial 19 = 9699690 ∧
    Nat.Coprime 29 59 ∧
    (29*59 ∣ (9699690:Nat)-31) ∧
    29 ∣ (9699690:Nat)-89 ∧
    59 ∣ (9699690:Nat)-149 ∧
    (31:Nat)<89 ∧ (31:Nat)<149 := by
  decide

#print axioms nineteen_primorial_two_resources

#print axioms spaced_band_count
#print axioms single_prime_odd_hit_budget
#print axioms single_prime_length_at_most
#print axioms owner_aggregate_odd_incidence_budget
end ChronologicalCover
