import Spacing

namespace ChronologicalCover

private theorem list_product_map_monotone {α : Type}
    (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).prod ≤ (xs.map g).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h x (by simp))
      (ih (fun y hy => h y (by simp [hy])))

private theorem product_of_powers {α : Type}
    (xs : List α) (k : α → Nat) (Q : Nat) :
    (xs.map (fun x => Q ^ k x)).prod =
      Q ^ (xs.map k).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih, Nat.pow_add]

private theorem list_prod_constant {α : Type}
    (xs : List α) (n : Nat) :
    (xs.map (fun _ => n)).prod = n ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [ih, Nat.pow_succ]
    simp only [Nat.mul_comm]

/-- Every bounded-height owner group g=(a, resources) has a
product of pairwise-coprime acquired factors dividing n-a.
The formula remains correct for arbitrary candidate offsets a<n;
requiring actual greedy ownership only strengthens hypotheses. -/
theorem local_owner_group_height (n : Nat)
    (g : Nat × List Nat)
    (hbound : g.1 < n)
    (hpair : g.2.Pairwise Nat.Coprime)
    (hdiv : ∀ p ∈ g.2, p ∣ n-g.1) :
    g.2.prod ∣ n-g.1 ∧ g.2.prod ≤ n-g.1 := by
  have hp := PrimeCapacity.factors_product_dvd (n-g.1)
    g.2 hpair hdiv
  exact ⟨hp, Nat.le_of_dvd (by omega) hp⟩

/-- One common endpoint n must simultaneously pay EVERY group
of actual owner factors. The global product cannot exceed the
product of the owner translates; this is stronger than the
coarse bound n^(number of groups). -/
theorem grouped_owner_height (n : Nat)
    (groups : List (Nat × List Nat))
    (h : ∀ g ∈ groups, g.1 < n ∧
      g.2.Pairwise Nat.Coprime ∧
      (∀ p ∈ g.2, p ∣ n-g.1)) :
    (groups.map (fun g => g.2.prod)).prod ≤
      (groups.map (fun g => n-g.1)).prod := by
  apply list_product_map_monotone
  intro g hg
  obtain ⟨hb,hpair,hdiv⟩ := h g hg
  exact (local_owner_group_height n g hb hpair hdiv).2

/-- Complete multiplicative CRT height tradeoff:
if there are t owner groups carrying M pairwise-coprime
factors at least Q, the common input must satisfy Q^M ≤ n^t.
No assumption that the owner groups are mutually independent. -/
theorem grouped_owner_count_height (n Q : Nat)
    (groups : List (Nat × List Nat))
    (h : ∀ g ∈ groups, g.1 < n ∧
      g.2.Pairwise Nat.Coprime ∧
      (∀ p ∈ g.2, p ∣ n-g.1))
    (hmin : ∀ g ∈ groups, ∀ p ∈ g.2, Q ≤ p) :
    Q ^ (groups.map (fun g => g.2.length)).sum ≤
      n ^ groups.length := by
  have hlow :
      (groups.map (fun g => Q^g.2.length)).prod ≤
      (groups.map (fun g => g.2.prod)).prod := by
    apply list_product_map_monotone
    intro g hg
    exact PrimeCapacity.product_minimum Q g.2
      (fun p hp => hmin g hg p hp)
  have hhigh := grouped_owner_height n groups h
  have hupper :
      (groups.map (fun g => n-g.1)).prod ≤
      (groups.map (fun _ => n)).prod := by
    apply list_product_map_monotone
    intro g hg
    omega
  have hprod : (groups.map (fun _ => n)).prod = n^groups.length :=
    list_prod_constant groups n
  calc
    Q ^ (groups.map (fun g => g.2.length)).sum =
      (groups.map (fun g => Q^g.2.length)).prod :=
        (product_of_powers groups (fun g => g.2.length) Q).symm
    _ ≤ (groups.map (fun g => g.2.prod)).prod := hlow
    _ ≤ (groups.map (fun g => n-g.1)).prod := hhigh
    _ ≤ (groups.map (fun _ => n)).prod := hupper
    _ = n^groups.length := hprod

/-- A genuine obstruction to bounded-OWNER-COUNT CRT assignments.
It is not yet a bounded-reciprocal-weight obstruction: a bounded
harmonic cost can still support many large-offset owners. -/
theorem impossible_grouped_crt_overheight (n Q : Nat)
    (groups : List (Nat × List Nat))
    (hheight : n^groups.length <
      Q ^ (groups.map (fun g => g.2.length)).sum)
    (h : ∀ g ∈ groups, g.1 < n ∧
      g.2.Pairwise Nat.Coprime ∧
      (∀ p ∈ g.2, p ∣ n-g.1))
    (hmin : ∀ g ∈ groups, ∀ p ∈ g.2, Q ≤ p) : False := by
  have hb := grouped_owner_count_height n Q groups h hmin
  omega

/-- If pairwise-coprime residue labels have a combined modulus
larger than BOTH endpoints, they cannot encode two distinct
common integers with the same assigned owner-offset residues.
This is the deterministic CRT compression constraint; it does
not prove that such a unique small endpoint cannot exist. -/
theorem unique_small_crt_endpoint
    (n m : Nat) (ps : List Nat) (assign : Nat → Nat)
    (hpair : ps.Pairwise Nat.Coprime)
    (hn : n < ps.prod) (hm : m < ps.prod)
    (hnres : ∀ p ∈ ps, assign p ≤ n ∧ p ∣ n-assign p)
    (hmres : ∀ p ∈ ps, assign p ≤ m ∧ p ∣ m-assign p) :
    n = m := by
  by_cases hnm : m < n
  · have hdiv : ∀ p ∈ ps, p ∣ n-m := by
      intro p hp
      have hpn := (hnres p hp).2
      have hpm := (hmres p hp).2
      have hd := Nat.dvd_sub hpn hpm
      have hgap : (n-assign p)-(m-assign p) = n-m := by
        have h₁ := (hnres p hp).1
        have h₂ := (hmres p hp).1
        omega
      simpa only [hgap] using hd
    have hprod := PrimeCapacity.factors_product_dvd (n-m) ps hpair hdiv
    have hlower := Nat.le_of_dvd (by omega : 0 < n-m) hprod
    omega
  · by_cases hmn : n < m
    · have hdiv : ∀ p ∈ ps, p ∣ m-n := by
        intro p hp
        have hpn := (hnres p hp).2
        have hpm := (hmres p hp).2
        have hd := Nat.dvd_sub hpm hpn
        have hgap : (m-assign p)-(n-assign p) = m-n := by
          have h₁ := (hnres p hp).1
          have h₂ := (hmres p hp).1
          omega
        simpa only [hgap] using hd
      have hprod := PrimeCapacity.factors_product_dvd (m-n) ps hpair hdiv
      have hlower := Nat.le_of_dvd (by omega : 0 < m-n) hprod
      omega
    · omega

/-- Adversarial falsifier: at n=13 the candidate 3 has an
entirely unconsumed atomic factor 5 (n-3=10), but is REJECTED
because 2 was acquired at selected owner 1 (n-1=12).
A synthetic CRT schedule assigning factor 5 to offset 3
satisfies local divisibility/height but violates greedy order. -/
theorem fresh_factor_does_not_force_candidate :
    5 ∣ (13:Nat)-3 ∧
    ¬ 5 ∣ (13:Nat)-1 ∧
    ¬ 5 ∣ (13:Nat)-2 ∧
    1 ∈ CausalCut.Anchored 13 ∧
    2 ∈ CausalCut.Anchored 13 ∧
    3 ∉ CausalCut.Anchored 13 := by
  decide

/-- Concrete GLOBAL CRT falsifier: at n=13 these two local
owner groups satisfy distinct coprime resource labels, valid
individual factor/divisibility budgets, and a combined modulus
30>13. Nevertheless the proposed owner 3 is NOT in the actual
greedy sequence: it is blocked by owner 1 via factor 2.
Hence local product height + CRT uniqueness + sparse owners
are insufficient to certify causal greedy realizability. -/
theorem fake_compressed_crt_schedule_n13 :
    let groups : List (Nat × List Nat) := [(1,[2,3]),(3,[5])]
    (∀ g ∈ groups, g.1 < 13 ∧
      g.2.Pairwise Nat.Coprime ∧
      (∀ p ∈ g.2, p ∣ (13:Nat)-g.1)) ∧
    13 < (groups.map (fun g => g.2.prod)).prod ∧
    3 ∉ CausalCut.Anchored 13 := by
  decide

#print axioms fake_compressed_crt_schedule_n13

#print axioms grouped_owner_height
#print axioms grouped_owner_count_height
#print axioms impossible_grouped_crt_overheight
#print axioms unique_small_crt_endpoint
#print axioms fresh_factor_does_not_force_candidate
end ChronologicalCover
