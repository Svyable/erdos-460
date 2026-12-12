import SeedRetirement

namespace Erdos460.OwnerCuts
open Erdos460.Acquisition Erdos460.SeedRetirement

abbrev Row := Nat × Nat

/-- The actual PR170 eligibility relation: a row is (target prime,slot).
    Its legal labels carry the actual positive acquisition offset. -/
def Legal (n Z R : Nat) (tau : Nat → Nat) (r : Row) (q : Nat) : Prop :=
  Prime q ∧ q ≠ r.1 ∧ q ∣ cofactor n r.1 r.2 ∧ Z < q ∧
  0 < tau q ∧ tau q < hit n r.1 r.2 ∧ R*q < r.1

/-- Every legal row lives on the progression from its actual owner,
    not from a freely chosen congruence representative. -/
theorem legal_owner_progression {n Z R : Nat} {tau : Nat → Nat}
    {r : Row} {q : Nat} (h : Ledger n tau)
    (hj : r.2 < n/r.1) (hd : hit n r.1 r.2 < n)
    (hl : Legal n Z R tau r q) :
    q ∣ hit n r.1 r.2 - tau q := by
  obtain ⟨hq,_,hdiv,_,_,hbefore,_⟩ := hl
  have howner := h.incidence q hq (by omega : tau q < n)
  have hrow : q ∣ n-hit n r.1 r.2 := by
    rw [hit_factor hj]
    obtain ⟨k,hk⟩ := hdiv
    rw [hk]
    refine ⟨r.1*k, ?_⟩
    rw [Nat.mul_left_comm]
  have hh := Nat.dvd_sub howner hrow
  rwa [show n-tau q-(n-hit n r.1 r.2) =
    hit n r.1 r.2-tau q by omega] at hh

/-- All weights are scaled nonnegative integers. The input list is a
    single endpoint's row ledger; no averaging or deduplication. -/
def mass (w : Row → Nat) (pick : Row → Bool) : List Row → Nat
  | [] => 0
  | r::rs => (if pick r then w r else 0) + mass w pick rs

def sumBy (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | b::bs => f b + sumBy f bs

theorem mass_mono (w : Row → Nat) (f g : Row → Bool) :
    ∀ rows : List Row,
      (∀ r ∈ rows, f r = true → g r = true) →
      mass w f rows ≤ mass w g rows
  | [], _ => by simp [mass]
  | r::rs, h => by
    have htail := mass_mono w f g rs (fun z hz => h z (by simp [hz]))
    have hhead := h r (by simp)
    cases hf : f r <;> cases hg : g r <;>
      simp [mass,hf,hg] at hhead ⊢ <;> omega

theorem mass_disjoint_or (w : Row → Nat) (f g : Row → Bool) :
    ∀ rows : List Row,
      (∀ r ∈ rows, ¬ (f r = true ∧ g r = true)) →
      mass w (fun r => f r || g r) rows =
        mass w f rows + mass w g rows
  | [], _ => by simp [mass]
  | r::rs, h => by
    have htail := mass_disjoint_or w f g rs (fun z hz => h z (by simp [hz]))
    have hhead := h r (by simp)
    cases hf : f r <;> cases hg : g r <;>
      simp [mass,hf,hg] at hhead ⊢ <;> omega

def load (w : Row → Nat) (owner : Row → Nat) (rows : List Row) (b : Nat) : Nat :=
  mass w (fun r => decide (owner r=b)) rows

/-- Counting an owner cut once agrees exactly with summing its owner
    loads. Different prime labels with the same offset are NOT distinct
    owner vertices. -/
theorem cut_partition (w : Row → Nat) (owner : Row → Nat)
    (rows : List Row) (U : List Nat) (hn : U.Nodup) :
    mass w (fun r => decide (owner r ∈ U)) rows =
      sumBy (load w owner rows) U := by
  induction U with
  | nil =>
    change mass w (fun _ => false) rows = 0
    induction rows with
    | nil => rfl
    | cons r rs ih => simp [mass,ih]
  | cons b bs ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    have he : (fun r : Row => decide (owner r ∈ b::bs)) =
        (fun r => decide (owner r=b) || decide (owner r ∈ bs)) := by
      funext r
      by_cases h : owner r=b <;> simp [h]
    rw [he,sumBy,← ih hnd]
    unfold load
    apply mass_disjoint_or
    intro r _ hr
    have h₁ : owner r=b := of_decide_eq_true hr.1
    have h₂ : owner r ∈ bs := of_decide_eq_true hr.2
    exact hnot (h₁ ▸ h₂)

theorem sum_capacity_excess (c l : Nat → Nat) (U : List Nat) :
    sumBy l U ≤ sumBy c U + sumBy (fun b => l b-c b) U := by
  induction U with
  | nil => simp [sumBy]
  | cons b bs ih =>
    simp only [sumBy]
    omega

/-- Owner-cut obstruction on the SAME endpoint, for EVERY legal
    indivisible assignment sigma. A row is forced when all its legal
    labels map to actual offsets in U. A supplied Boolean selector
    may underapproximate this exact forced set, never overapproximate. -/
theorem actual_owner_cut_lower {n Z R : Nat} {tau : Nat → Nat}
    (rows : List Row) (w : Row → Nat) (cap : Nat → Nat)
    (U : List Nat) (hn : U.Nodup) (forced : Row → Bool)
    (hforced : ∀ r ∈ rows, forced r = true →
      ∀ q, Legal n Z R tau r q → tau q ∈ U)
    (sigma : Row → Nat)
    (hlegal : ∀ r ∈ rows, Legal n Z R tau r (sigma r)) :
    mass w forced rows - sumBy cap U ≤
      sumBy (fun b => load w (fun r => tau (sigma r)) rows b-cap b) U := by
  let owner (r : Row) := tau (sigma r)
  have hm := mass_mono w forced (fun r => decide (owner r ∈ U)) rows (by
    intro r hr hf
    exact decide_eq_true (hforced r hr hf (sigma r) (hlegal r hr)))
  rw [cut_partition w owner rows U hn] at hm
  have hc := sum_capacity_excess cap (load w owner rows) U
  change mass w forced rows - sumBy cap U ≤
    sumBy (fun b => load w owner rows b-cap b) U
  omega

/-- Fractional tickets can split this weight-two row across capacities
    one and one. Any indivisible assignment has one unit excess.
    Thus passing every fractional cut is not the original PR170 target. -/
theorem indivisible_gap (b : Nat) (hb : b=1 ∨ b=2) :
    (if b=1 then 2 else 0)-1 + ((if b=2 then 2 else 0)-1) = 1 := by
  rcases hb with rfl|rfl <;> decide

#print axioms legal_owner_progression
#print axioms mass_mono
#print axioms mass_disjoint_or
#print axioms cut_partition
#print axioms sum_capacity_excess
#print axioms actual_owner_cut_lower
#print axioms indivisible_gap
end Erdos460.OwnerCuts


namespace Erdos460.OwnerCuts
open Erdos460.Acquisition Erdos460.SeedRetirement

/-- A late acquired label carries an exact earlier-slot debt. If its
    owner is b and n-b=p*c, every positive prior p-hit b-k*p was
    rejected by a distinct-from-p earlier label dividing c+k.
    That earlier label cannot divide the central cofactor c, by
    ledger synchrony. This is a strict descent on ACTUAL owner times. -/
theorem delayed_label_debt {n p c k : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hb : tau p < n)
    (hcenter : n-tau p=p*c) (hk : 0 < k) (hbefore : k*p < tau p) :
    ∃ q, Prime q ∧ q ≠ p ∧ q ∣ (c+k) ∧ ¬ q ∣ c ∧
      tau q < tau p-k*p ∧ q ≤ (tau p-k*p)-tau q := by
  have hpp : 0 < p := by have := hp.1; omega
  have hkp : 0 < k*p := Nat.mul_pos hk hpp
  have hfactor : n-(tau p-k*p)=p*(c+k) := by
    rw [Nat.mul_add,Nat.mul_comm p k]
    omega
  have hpd : p ∣ n-(tau p-k*p) := by
    rw [hfactor]
    exact Nat.dvd_mul_right _ _
  obtain ⟨q,hq,hne,hqd,hqt,hgap⟩ :=
    delayed_gap h (by omega : tau p-k*p < n) hp hpd
      (by omega : tau p-k*p < tau p)
  have hqc : q ∣ c+k := by
    rw [hfactor] at hqd
    exact (prime_coprime_distinct hq hp hne).dvd_of_dvd_mul_left hqd
  have hnot : ¬ q ∣ c := by
    intro hc
    have hqcenter : q ∣ n-tau p := by
      rw [hcenter]
      obtain ⟨t,ht⟩ := hc
      rw [ht]
      exact ⟨p*t, by rw [Nat.mul_left_comm]⟩
    have hs := h.synchrony p q hp hq hb hqcenter
    omega
  exact ⟨q,hq,hne,hqc,hnot,hqt,hgap⟩

/-- A reused predecessor label in two prior slots divides their
    positive index separation, not the much larger offset gap. -/
theorem debt_repeat_gap {c i j q : Nat} (hij : i < j)
    (hi : q ∣ c+i) (hj : q ∣ c+j) : q ≤ j-i := by
  have hd := Nat.dvd_sub hj hi
  rw [show c+j-(c+i)=j-i by omega] at hd
  exact Nat.le_of_dvd (by omega : 0 < j-i) hd

/-- A genuine rough, seed-free prior interval therefore owes distinct
    POSITIVE earlier labels. No rough-slot supply is asserted here.
    The resulting labels need not be legal blockers of the original
    target row; this is a debt graph, not a replacement assignment. -/
theorem distinct_positive_debt {n p c K : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hb : tau p < n)
    (hcenter : n-tau p=p*c) (ks : List Nat) (hnd : ks.Nodup)
    (hslots : ∀ k ∈ ks, 0 < k ∧ k ≤ K ∧ k*p < tau p)
    (hrough : ∀ k ∈ ks, ∀ q, Prime q → q ∣ c+k → K < q)
    (hseed : ∀ k ∈ ks, ∀ q, Prime q → q ∣ c+k → ¬ q ∣ n) :
    ∃ f : Nat → Nat,
      (∀ k ∈ ks, Prime (f k) ∧ f k ≠ p ∧ f k ∣ c+k ∧
        ¬ f k ∣ c ∧ K < f k ∧ 0 < tau (f k) ∧
        tau (f k) < tau p-k*p) ∧ (ks.map f).Nodup := by
  classical
  have hex : ∀ k ∈ ks, ∃ q, Prime q ∧ q ≠ p ∧ q ∣ c+k ∧
      ¬ q ∣ c ∧ K < q ∧ 0 < tau q ∧ tau q < tau p-k*p := by
    intro k hk
    obtain ⟨hpos,_,hprev⟩ := hslots k hk
    obtain ⟨q,hq,hne,hdiv,hnot,hqt,_⟩ :=
      delayed_label_debt h hp hb hcenter hpos hprev
    have ha := anchor_owner (ledger_to_schedule h) (by omega : 0 < n) hq
    have hn : tau q ≠ 0 := fun hz => hseed k hk q hq hdiv (ha.mp hz)
    exact ⟨q,hq,hne,hdiv,hnot,hrough k hk q hq hdiv,
      Nat.pos_of_ne_zero hn,hqt⟩
  let f (k : Nat) := if hk : k ∈ ks then Classical.choose (hex k hk) else 0
  have hf : ∀ k ∈ ks, Prime (f k) ∧ f k ≠ p ∧ f k ∣ c+k ∧
      ¬ f k ∣ c ∧ K < f k ∧ 0 < tau (f k) ∧
      tau (f k) < tau p-k*p := by
    intro k hk
    simpa only [f,dite_eq_left hk] using Classical.choose_spec (hex k hk)
  refine ⟨f,hf,?_⟩
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hnd)
  intro i j hi hj hne he
  obtain ⟨_,_,hdi,_,hKi,_,_⟩ := hf i hi
  obtain ⟨_,_,hdj,_,hKj,_,_⟩ := hf j hj
  have hiK := (hslots i hi).2.1
  have hjK := (hslots j hj).2.1
  by_cases hij : i < j
  · have hgap := debt_repeat_gap hij hdi (he ▸ hdj)
    omega
  · have hji : j < i := by omega
    have hgap := debt_repeat_gap hji hdj (he ▸ hdi)
    omega

#print axioms delayed_label_debt
#print axioms debt_repeat_gap
#print axioms distinct_positive_debt
end Erdos460.OwnerCuts
