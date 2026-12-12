import Lean.Elab.Tactic.Omega

namespace PrimeCapacity

/-- A factor coprime to every member is coprime to their product. -/
theorem coprime_product (p : Nat) (xs : List Nat)
    (h : ∀ q ∈ xs, Nat.Coprime p q) :
    Nat.Coprime p xs.prod := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.prod_cons]
    exact (h q (by simp)).mul_right
      (ih (fun x hx => h x (by simp [hx])))

/-- Pairwise coprime factors of m have product dividing m. -/
theorem factors_product_dvd (m : Nat) (xs : List Nat)
    (hpair : xs.Pairwise Nat.Coprime)
    (hdiv : ∀ p ∈ xs, p ∣ m) :
    xs.prod ∣ m := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have hh := List.pairwise_cons.mp hpair
    have hcop : Nat.Coprime p ps.prod :=
      coprime_product p ps hh.1
    have htail : ps.prod ∣ m :=
      ih hh.2 (fun q hq => hdiv q (by simp [hq]))
    simpa only [List.prod_cons] using
      hcop.mul_dvd_of_dvd_of_dvd (hdiv p (by simp)) htail

/-- Uniform lower bound on the product of a list of large factors. -/
theorem product_minimum (Q : Nat) (xs : List Nat)
    (h : ∀ p ∈ xs, Q ≤ p) :
    Q ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have hp : Q ≤ p := h p (by simp)
    have htail := ih (fun q hq => h q (by simp [hq]))
    simpa [List.prod_cons, List.length_cons, Nat.pow_succ,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.mul_le_mul htail hp

/-- Exact, finite multiplicative resource capacity.
At any one offset c < n, pairwise coprime factors all at least Q
can number at most R - 1 whenever Q^R > n.
No prime-distribution hypothesis is used. -/
theorem single_owner_capacity
    (n c Q R : Nat) (xs : List Nat)
    (hc : c < n) (hQ : 0 < Q) (hlarge : n < Q ^ R)
    (hpair : xs.Pairwise Nat.Coprime)
    (hdiv : ∀ p ∈ xs, p ∣ n - c)
    (hmin : ∀ p ∈ xs, Q ≤ p) :
    xs.length < R := by
  have hdivprod := factors_product_dvd (n-c) xs hpair hdiv
  have hsize : xs.prod ≤ n-c :=
    Nat.le_of_dvd (by omega) hdivprod
  have hminprod := product_minimum Q xs hmin
  by_cases hl : xs.length < R
  · exact hl
  · have hlength : R ≤ xs.length := by omega
    have hpowers : Q^R ≤ Q^xs.length :=
      Nat.pow_le_pow_right hQ hlength
    omega

#print axioms coprime_product
#print axioms factors_product_dvd
#print axioms product_minimum
#print axioms single_owner_capacity

end PrimeCapacity

namespace PrimeCapacity

private theorem sum_map_monotone {α : Type} (xs : List α)
    (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    omega

private theorem sum_map_add {α : Type} (xs : List α)
    (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum =
      (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sum_map_zero {α : Type} (xs : List α) :
    (xs.map fun _ => (0 : Nat)).sum = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem sum_biswap {α β : Type}
    (xs : List α) (ys : List β) (w : α → β → Nat) :
    (ys.map (fun y => (xs.map (fun x => w x y)).sum)).sum =
    (xs.map (fun x => (ys.map (fun y => w x y)).sum)).sum := by
  induction ys with
  | nil =>
    simpa using (sum_map_zero xs).symm
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    rw [← sum_map_add xs (fun x => w x y) (fun x => (ys.map fun z => w x z).sum)]

private theorem sum_if_member (xs : List Nat) (c : Nat) (w : Nat → Nat)
    (hc : c ∈ xs) :
    w c ≤ (xs.map fun x => if x = c then w x else 0).sum := by
  induction xs with
  | nil => simp at hc
  | cons x xs ih =>
    simp only [List.mem_cons] at hc
    simp only [List.map_cons, List.sum_cons]
    rcases hc with rfl | hc
    · simp
    · have ht := ih hc
      omega

private theorem sum_if_count {α : Type} (xs : List α)
    (f : α → Bool) (k : Nat) :
    (xs.map fun x => if f x then k else 0).sum =
      (xs.filter f).length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hf : f x
    · simp [ih]
    · simp [ih, Nat.add_mul, Nat.add_comm]

private theorem sum_map_scale {α : Type} (xs : List α)
    (w : α → Nat) (R : Nat) :
    (xs.map fun x => R * w x).sum = R * (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, Nat.mul_add]

/-- Finite assignment capacity as a weighted *aggregate* inequality.
Unlike independent one-factor lower bounds, it accounts for repeated
owners with an exact fiber-count limit R. -/
theorem bounded_fiber_charge {α : Type}
    (owners : List Nat) (claims : List α)
    (assign : α → Nat) (cost : α → Nat)
    (w : Nat → Nat) (R : Nat)
    (howner : ∀ x ∈ claims, assign x ∈ owners)
    (hcost : ∀ x ∈ claims, cost x ≤ w (assign x))
    (hcap : ∀ c ∈ owners,
      (claims.filter (fun x => decide (assign x = c))).length ≤ R) :
    (claims.map cost).sum ≤ R * (owners.map w).sum := by
  have hupper : (claims.map cost).sum ≤
      (claims.map (fun x =>
        (owners.map (fun c => if c = assign x then w c else 0)).sum)).sum := by
    apply sum_map_monotone
    intro x hx
    exact Nat.le_trans (hcost x hx)
      (sum_if_member owners (assign x) w (howner x hx))
  have hswap := sum_biswap owners claims
    (fun c x => if c = assign x then w c else 0)
  have hupper' : (owners.map (fun c =>
      (claims.map (fun x => if c = assign x then w c else 0)).sum)).sum
      ≤ (owners.map (fun c => R * w c)).sum := by
    apply sum_map_monotone
    intro c hc
    have heq : (claims.map (fun x => if c = assign x then w c else 0)).sum
        = (claims.filter (fun x => decide (assign x = c))).length * w c := by
      simpa [eq_comm] using
        sum_if_count claims (fun x => decide (assign x = c)) (w c)
    rw [heq]
    exact Nat.mul_le_mul_right _ (hcap c hc)
  calc
    (claims.map cost).sum ≤
      (claims.map (fun x =>
        (owners.map (fun c => if c = assign x then w c else 0)).sum)).sum :=
        hupper
    _ = (owners.map (fun c =>
      (claims.map (fun x => if c = assign x then w c else 0)).sum)).sum :=
        hswap
    _ ≤ (owners.map (fun c => R * w c)).sum := hupper'
    _ = R * (owners.map w).sum := sum_map_scale owners w R

#print axioms bounded_fiber_charge

end PrimeCapacity

namespace PrimeCapacity

/-- A full finite charge theorem. Every claim x=(p,b) has a selected
owner c=assign x with c ≤ b and p | n-c. The factors are pairwise
coprime, all at least Q. If Q^(R+1)>n, each owner carries at most R
claims. Hence *all* claimed reciprocal floors, including those with
colliding owners, are bounded by R times the true owner cost. -/
theorem factor_deadline_mass_budget
    (n K Q R : Nat) (owners : List Nat)
    (claims : List (Nat × Nat))
    (assign : Nat × Nat → Nat)
    (hQ : 0 < Q) (hheight : n < Q^(R+1))
    (hpair : claims.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (howner : ∀ x ∈ claims, assign x ∈ owners)
    (hpositive : ∀ x ∈ claims, 0 < assign x)
    (hunder : ∀ x ∈ claims, assign x < n)
    (hdeadline : ∀ x ∈ claims, assign x ≤ x.2)
    (hdiv : ∀ x ∈ claims, x.1 ∣ n - assign x)
    (hminimum : ∀ x ∈ claims, Q ≤ x.1) :
    (claims.map (fun x => K / x.2)).sum ≤
      R * (owners.map (fun c => if c = 0 then 0 else K / c)).sum := by
  apply bounded_fiber_charge owners claims assign
      (fun x => K / x.2)
      (fun c => if c = 0 then 0 else K / c) R howner
  · intro x hx
    have hp := hpositive x hx
    have hd := hdeadline x hx
    simp [show assign x ≠ 0 by omega]
    exact Nat.div_le_div_left hd hp
  · intro c hc
    let fiber := claims.filter (fun x => decide (assign x = c))
    change fiber.length ≤ R
    by_cases hem : fiber = []
    · simp [hem]
    obtain ⟨x₀,hx₀⟩ : ∃ x₀, x₀ ∈ fiber := by
      cases hxs : fiber with
      | nil => exact False.elim (hem hxs)
      | cons x xs => exact ⟨x, by simp⟩
    let ps := fiber.map Prod.fst
    have hpair' : ps.Pairwise Nat.Coprime := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.filter _ hpair
    have hfacts : ∀ p ∈ ps, p ∣ n-c := by
      intro p hp
      obtain ⟨x,hx,hxp⟩ := List.mem_map.mp hp
      have hxorig : x ∈ claims := (List.mem_filter.mp hx).1
      have howner_eq : assign x = c :=
        by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hx).2
      subst c
      simpa [←hxp] using hdiv x hxorig
    have hmins : ∀ p ∈ ps, Q ≤ p := by
      intro p hp
      obtain ⟨x,hx,hxp⟩ := List.mem_map.mp hp
      have hineq := hminimum x (List.mem_filter.mp hx).1
      simpa [hxp] using hineq
    have hxorig : x₀ ∈ claims := (List.mem_filter.mp hx₀).1
    have heq : assign x₀ = c := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp hx₀).2
    have hc_lt : c < n := by
      rw [←heq]
      exact hunder x₀ hxorig
    have hfcsize :=
      single_owner_capacity n c Q (R+1) ps hc_lt hQ
        hheight hpair' hfacts hmins
    simpa [ps, fiber] using (Nat.le_of_lt_succ hfcsize)

#print axioms factor_deadline_mass_budget

end PrimeCapacity
