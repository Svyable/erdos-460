import PrimeTicket

/-!
Global retirement by prime-label multiplicity. Every fibre is indexed by an
actual blocking prime; several labels may have the same owner. All blocks use
the same prime inventory and the same bound K. The finite inequalities below
do not assume an analytic supply theorem or bounded selected reciprocal cost.
-/
namespace Erdos460.PrimeMultiplicity
open Erdos460.Acquisition Erdos460.SeedRetirement
open Erdos460.OwnerCuts Erdos460.PrimeTicket

private theorem scaled_mass_cap (A C : Nat) (w : Row → Nat) :
    ∀ rows : List Row, (∀ r ∈ rows, A*w r ≤ C) →
      A*mass w (fun _ => true) rows ≤ rows.length*C
  | [], _ => by simp [mass]
  | r::rs, h => by
      have hh := h r (by simp)
      have ht := scaled_mass_cap A C w rs (fun s hs => h s (by simp [hs]))
      change A*(w r+mass w (fun _ => true) rs) ≤ (rs.length+1)*C
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega

private theorem sum_scaled_cap (A B : Nat) (f g : Nat → Nat) :
    ∀ qs : List Nat, (∀ q ∈ qs, A*f q ≤ B*g q) →
      A*sumBy f qs ≤ B*sumBy g qs
  | [], _ => by simp [sumBy]
  | q::qs, h => by
      have hh := h q (by simp)
      have ht := sum_scaled_cap A B f g qs (fun r hr => h r (by simp [hr]))
      simp only [sumBy, Nat.mul_add]
      exact Nat.add_le_add hh ht

/-- At most K legal incidences per DISTINCT PRIME LABEL, across all blocks.
The same owner may hold arbitrarily many listed prime labels. Repetitions
inside a fibre are permitted and count against K. -/
theorem bounded_label_mass {n Z R D K : Nat} {tau : Nat → Nat}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (qs : List Nat) (hnd : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q)
    (rows : Nat → List Row) (w : Row → Nat)
    (hcount : ∀ q ∈ qs, (rows q).length ≤ K)
    (hedge : ∀ q ∈ qs, ∀ r ∈ rows q,
      Legal n Z R tau r q ∧ r.1 ≤ n ∧ r.1*w r ≤ D*r.1.log2) :
    R*sumBy (fun q => mass w (fun _ => true) (rows q)) qs ≤
      8*D*K*n.log2 := by
  have hf : ∀ q ∈ qs,
      (n*R)*mass w (fun _ => true) (rows q) ≤
        (8*D*K)*((n/q)*q.log2) := by
    intro q hq
    have ht : ∀ r ∈ rows q, (n*R)*w r ≤ 8*D*((n/q)*q.log2) := by
      intro r hr
      obtain ⟨hl, hp, hw⟩ := hedge q hq r hr
      obtain ⟨hqp, _, _, hbig, _, _, hsep⟩ := hl
      have hqn : q ≤ n := by
        have he := Nat.mul_le_mul_right q hR
        rw [Nat.one_mul] at he
        omega
      exact ticket_floor hqp.1 hR (by omega) hsep hqn hw
    have hc := scaled_mass_cap (n*R) (8*D*((n/q)*q.log2)) w (rows q) ht
    calc
      _ ≤ (rows q).length*(8*D*((n/q)*q.log2)) := hc
      _ ≤ K*(8*D*((n/q)*q.log2)) :=
        Nat.mul_le_mul_right _ (hcount q hq)
      _ = _ := by ac_rfl
  have ht := sum_scaled_cap (n*R) (8*D*K)
    (fun q => mass w (fun _ => true) (rows q))
    (fun q => (n/q)*q.log2) qs hf
  have hp := all_multiples qs hprime hnd n
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n*(R*sumBy (fun q => mass w (fun _ => true) (rows q)) qs) =
        (n*R)*sumBy (fun q => mass w (fun _ => true) (rows q)) qs := by
          rw [Nat.mul_assoc]
    _ ≤ (8*D*K)*sumBy (fun q => (n/q)*q.log2) qs := ht
    _ ≤ (8*D*K)*(n*n.log2) := Nat.mul_le_mul_left _ hp
    _ = n*(8*D*K*n.log2) := by ac_rfl

theorem sum_filter_partition (f : Nat → Nat) (keep : Nat → Bool) :
    ∀ qs : List Nat,
      sumBy f qs = sumBy f (qs.filter keep) +
        sumBy f (qs.filter (fun q => !keep q))
  | [] => rfl
  | q::qs => by
      have ht := sum_filter_partition f keep qs
      cases hk : keep q <;> simp [List.filter_cons, hk, sumBy] at ht ⊢ <;> omega

/-- Exact residual inequality for the labels used more than K times.
Low-use mass is retired once globally, not once for each owner or block. -/
theorem heavy_label_residual {n Z R D K : Nat} {tau : Nat → Nat}
    (hn : 0 < n) (hR : 0 < R) (hz : R ≤ Z)
    (qs : List Nat) (hnd : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q)
    (rows : Nat → List Row) (w : Row → Nat)
    (hedge : ∀ q ∈ qs, ∀ r ∈ rows q,
      Legal n Z R tau r q ∧ r.1 ≤ n ∧ r.1*w r ≤ D*r.1.log2) :
    R*sumBy (fun q => mass w (fun _ => true) (rows q)) qs ≤
      8*D*K*n.log2 +
        R*sumBy (fun q => mass w (fun _ => true) (rows q))
          (qs.filter (fun q => !(decide ((rows q).length ≤ K)))) := by
  let keep (q : Nat) : Bool := decide ((rows q).length ≤ K)
  have hl := bounded_label_mass hn hR hz (qs.filter keep)
    (List.Pairwise.filter _ hnd)
    (fun q hq => hprime q (List.mem_filter.mp hq).1) rows w
    (fun q hq => of_decide_eq_true (List.mem_filter.mp hq).2)
    (fun q hq => hedge q (List.mem_filter.mp hq).1)
  have hp := sum_filter_partition
    (fun q => mass w (fun _ => true) (rows q)) keep qs
  rw [hp, Nat.mul_add]
  exact Nat.add_le_add_right hl _

/-- A single prime larger than the slot window cannot pay two slots of
the same target prime. No primality assumption on the blocker is needed. -/
theorem cofactor_slot_unique {n p q i j J : Nat}
    (hq : J < q) (hi : i < J) (hj : j < J)
    (hin : i < n/p) (hjn : j < n/p)
    (hdi : q ∣ cofactor n p i) (hdj : q ∣ cofactor n p j) : i = j := by
  by_cases he : i = j
  · exact he
  · by_cases hij : i < j
    · exact False.elim (same_prime_two_slots_impossible hij hjn
        (by omega : j-i ≤ J) hq hdi hdj)
    · have hji : j < i := by omega
      exact False.elim (same_prime_two_slots_impossible hji hin
        (by omega : i-j ≤ J) hq hdj hdi)

/-- Thus a prime-label fibre in a duplicate-free row inventory has distinct
TARGET primes. Concentration at a prime loses no factor J in target count. -/
theorem label_fibre_distinct_targets {n q J : Nat}
    (hq : J < q) (rows : List Row) (hnd : rows.Nodup)
    (hrow : ∀ r ∈ rows, r.2 < J ∧ r.2 < n/r.1 ∧
      q ∣ cofactor n r.1 r.2) :
    (rows.map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hnd)
  intro a b ha hb hab he
  apply hab
  rcases a with ⟨p,i⟩
  rcases b with ⟨r,j⟩
  change p = r at he
  subst r
  obtain ⟨hi,hin,hdi⟩ := hrow (p,i) ha
  obtain ⟨hj,hjn,hdj⟩ := hrow (p,j) hb
  have hij := cofactor_slot_unique hq hi hj hin hjn hdi hdj
  exact congrArg (fun k => (p,k)) hij

/-- Multiplicity is indispensable even for the actual n=13 ticket. -/
theorem multiplicity_required :
    mass (fun _ => 2) (fun _ => true) (List.replicate 61 (5,0)) = 122 ∧
      8*5*1*(Nat.log2 13) < 122 := by decide

#print axioms bounded_label_mass
#print axioms sum_filter_partition
#print axioms heavy_label_residual
#print axioms cofactor_slot_unique
#print axioms label_fibre_distinct_targets
#print axioms multiplicity_required
end Erdos460.PrimeMultiplicity
