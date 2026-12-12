import DynamicCharge
import Middle

namespace DynamicPrimeColumn
open PrimeCapacity PrimeCausalCRT PrimeResonance ChronologicalCover CausalCut

/-- NEW CHARGE BRIDGE. There is NO assumed complete blocker list:
if all first L p-hits fail to be selected, the true causal rejection
certificate itself produces L pairwise distinct atomic blockers
q≥L, each initially unowned at offset 0. The exact multiplicative
resource budget then transfers all L reciprocal deadlines to the
ACTUAL greedy weight.

OffPrimeRough is the explicit arithmetic sieve hypothesis, not
an assumption about the choices made by the greedy scan. -/
theorem all_rejected_hits_pay_actual_cost
    (n p r L R K : Nat)
    (hp : Atomic p) (hres : r=n%p) (hrpos : 0<r)
    (hL : 0<L) (hheight : n<L^(R+1))
    (hwithin : ∀ i<L, r+i*p<n)
    (hrough : OffPrimeRough n r p L)
    (hnone : ∀ i<L, r+i*p∉Anchored n) :
    ((List.finRange L).map (fun i => K/(r+i.val*p))).sum ≤
      R * scaledWeight K (Anchored n) := by
  classical
  have hcert (i : Fin L) :
      ∃ z : Nat × Nat,
        z.2 ∈ Anchored n ∧ 0<z.2 ∧ z.2<r+i.val*p ∧
        Atomic z.1 ∧ z.1≠p ∧ L≤z.1 ∧
        z.1 ∣ n-(r+i.val*p) ∧ z.1 ∣ n-z.2 := by
    obtain ⟨c,hc,hcpos,hc_lt,q,hq,hne,hqL,hqb,hqc⟩ :=
      rejected_hit_dynamic_offprime n p r L i.val hp hres hrpos
        hwithin hnone hrough i.isLt
    exact ⟨(q,c),hc,hcpos,hc_lt,hq,hne,hqL,hqb,hqc⟩
  let chosen (i : Fin L) : Nat × Nat := Classical.choose (hcert i)
  have spec (i : Fin L) :
        (chosen i).2 ∈ Anchored n ∧
        0<(chosen i).2 ∧
        (chosen i).2 < r+i.val*p ∧
        Atomic (chosen i).1 ∧
        (chosen i).1≠p ∧ L≤(chosen i).1 ∧
        (chosen i).1 ∣ n-(r+i.val*p) ∧
        (chosen i).1 ∣ n-(chosen i).2 :=
    Classical.choose_spec (hcert i)
  let claims : List (Nat × Nat) :=
    (List.finRange L).map (fun i => ((chosen i).1,r+i.val*p))
  have hpair : claims.Pairwise (fun x y => Nat.Coprime x.1 y.1) := by
    apply List.Pairwise.map
      (fun i : Fin L => ((chosen i).1,r+i.val*p))
      (fun i j hij => by
        have hijn : i.val < j.val := hij
        obtain ⟨_,_,_,hpi,hnepi,hL_i,hdivi,_⟩ := spec i
        obtain ⟨_,_,_,hpj,hnepj,hL_j,hdivj,_⟩ := spec j
        have hdiff : (chosen i).1 ≠ (chosen j).1 := by
          intro heq
          have hcop : Nat.Coprime (chosen i).1 p :=
            atomic_distinct_coprime _ _ hpi hp hnepi
          have hdivj : (chosen i).1 ∣ n-(r+j.val*p) := by
            simpa only [heq] using hdivj
          have hgap : (chosen i).1 ∣ j.val-i.val :=
            cross_prime_index_spacing n r p (chosen i).1
              i.val j.val hijn (hwithin j.val j.isLt)
              hcop hdivi hdivj
          have hle : (chosen i).1 ≤ j.val-i.val :=
            Nat.le_of_dvd (by omega) hgap
          omega
        exact atomic_distinct_coprime _ _ hpi hpj hdiff)
      (List.pairwise_lt_finRange L)
  have hwitness : ∀ x ∈ claims, ∃ c ∈ Anchored n,
      0<c ∧ c≤x.2 ∧ c<n ∧ x.1 ∣ n-c := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := List.mem_map.mp hx
    subst x
    obtain ⟨hc,hpos,hcb,_,_,_,_,hdiv⟩ := spec i
    have hb_lt := hwithin i.val i.isLt
    exact ⟨(chosen i).2,hc,hpos,by omega,by omega,hdiv⟩
  have hminimum : ∀ x ∈ claims, L ≤ x.1 := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := List.mem_map.mp hx
    subst x
    exact (spec i).2.2.2.2.2.1
  have hbudget := witnessed_deadline_mass n L R K
    (Anchored n) claims hL hheight hpair hwitness hminimum
  simpa [claims, List.map_map, Function.comp_def] using hbudget

/-- EFFECTIVE GREEDY FLIP: an exact integer test of the
arithmetic off-prime-rough condition and a strict excess
of reciprocal deadline demand over the true owner budget
FORCES an acquired p on the first L hits, without requiring
BlockerComplete or supplying any prime-owner function. -/
theorem dynamic_cost_deficit_forces_p_acquisition
    (n p r L R K : Nat)
    (hp : Atomic p) (hres : r=n%p) (hrpos : 0<r)
    (hL : 0<L) (hheight : n<L^(R+1))
    (hwithin : ∀ i<L, r+i*p<n)
    (hrough : OffPrimeRough n r p L)
    (hexcess : R*scaledWeight K (Anchored n) <
      ((List.finRange L).map (fun i => K/(r+i.val*p))).sum) :
    ∃ i<L, r+i*p ∈ Anchored n ∧ p ∣ n-(r+i*p) := by
  apply Classical.byContradiction
  intro hbad
  have hnone : ∀ i<L, r+i*p∉Anchored n := by
    intro i hi hsel
    have hdiv : p ∣ n-(r+i*p) := by
      have hform : r + p*(n/p) = n := by
        simpa only [hres] using (Nat.mod_add_div n p)
      have hsub : n-r = p*(n/p) := by omega
      have hpr : p ∣ n-r := by
        rw [hsub]
        exact Nat.dvd_mul_right p (n/p)
      exact progression_factor n r p i
        (Nat.le_of_lt (hwithin i hi)) hpr
    exact hbad ⟨i,hi,hsel,hdiv⟩
  have hb := all_rejected_hits_pay_actual_cost
    n p r L R K hp hres hrpos hL hheight hwithin hrough hnone
  omega

#print axioms all_rejected_hits_pay_actual_cost
#print axioms dynamic_cost_deficit_forces_p_acquisition
end DynamicPrimeColumn
