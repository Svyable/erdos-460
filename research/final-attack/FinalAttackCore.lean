set_option autoImplicit false
set_option warningAsError true

namespace Erdos460Final

/-- Acceptance of offset `a` against the already selected offsets `B`.
Offset `0` is included in `B` once the scan bound is positive. -/
def Accepts (n a : Nat) (B : List Nat) : Prop :=
  ∀ b ∈ B, Nat.gcd (n - a) (n - b) = 1

instance (n a : Nat) (B : List Nat) : Decidable (Accepts n a B) := by
  unfold Accepts
  infer_instance

/-- Selected offsets strictly below the scan bound.  Thus `sel n n`
is the full anchored history for offsets `0, ..., n-1`. -/
def sel (n : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => if Accepts n k (sel n k) then sel n k ++ [k] else sel n k

theorem mem_sel_succ {n k a : Nat} :
    a ∈ sel n (k + 1) ↔ a ∈ sel n k ∨ (a = k ∧ Accepts n k (sel n k)) := by
  show a ∈ (if Accepts n k (sel n k) then sel n k ++ [k] else sel n k) ↔ _
  by_cases h : Accepts n k (sel n k) <;> simp [h]

theorem sel_subset_succ (n k : Nat) : ∀ a ∈ sel n k, a ∈ sel n (k + 1) := by
  intro a ha
  exact mem_sel_succ.mpr (Or.inl ha)

theorem sel_mono {n k l : Nat} (h : k ≤ l) : ∀ a ∈ sel n k, a ∈ sel n l := by
  induction l with
  | zero =>
      have : k = 0 := Nat.eq_zero_of_le_zero h
      subst this
      intro a ha
      exact ha
  | succ l ih =>
      intro a ha
      by_cases hk : k ≤ l
      · exact sel_subset_succ n l a (ih hk a ha)
      · have : k = l + 1 := by omega
        subst this
        exact ha

theorem mem_sel_lt {n k a : Nat} (ha : a ∈ sel n k) : a < k := by
  induction k with
  | zero => simp [sel] at ha
  | succ k ih =>
      rw [mem_sel_succ] at ha
      rcases ha with ha | ⟨rfl, -⟩
      · have := ih ha
        omega
      · omega

/-- Selected endpoint values are pairwise coprime. -/
theorem selected_pairwise {n k b c : Nat} (hb : b ∈ sel n k)
    (hc : c ∈ sel n k) (hbc : b < c) :
    Nat.gcd (n - c) (n - b) = 1 := by
  induction k with
  | zero => simp [sel] at hc
  | succ k ih =>
      rw [mem_sel_succ] at hb hc
      rcases hc with hc | ⟨rfl, hacc⟩
      · rcases hb with hb | ⟨rfl, -⟩
        · exact ih hb hc
        · have := mem_sel_lt hc
          omega
      · rcases hb with hb | ⟨rfl, -⟩
        · exact hacc b hb
        · omega

/-- Mandatory acceptance: if `a` is coprime to every earlier selected
endpoint value, the scan cannot reject it. -/
theorem mandatory_acceptance {n a : Nat}
    (h : Accepts n a (sel n a)) : a ∈ sel n (a + 1) := by
  exact mem_sel_succ.mpr (Or.inr ⟨rfl, h⟩)

/-- Every rejected offset has an earlier selected witness sharing a
nontrivial gcd.  This is the exact greedy coverage statement. -/
theorem rejected_witness {n k a : Nat} (ha : a < k) (han : a < n)
    (hnot : a ∉ sel n k) :
    ∃ b ∈ sel n a, b < a ∧ 1 < Nat.gcd (n - a) (n - b) := by
  by_cases hacc : Accepts n a (sel n a)
  · exact absurd (sel_mono (by omega : a + 1 ≤ k) a (mandatory_acceptance hacc)) hnot
  · obtain ⟨b, hb, hne⟩ :
        ∃ b ∈ sel n a, Nat.gcd (n - a) (n - b) ≠ 1 := by
      apply Classical.byContradiction
      intro h
      apply hacc
      intro b hb
      by_cases hne : Nat.gcd (n - a) (n - b) = 1
      · exact hne
      · exact absurd ⟨b, hb, hne⟩ h
    refine ⟨b, hb, mem_sel_lt hb, ?_⟩
    have hpos : 0 < Nat.gcd (n - a) (n - b) := by
      apply Nat.gcd_pos_of_pos_left
      omega
    omega

/-- A common divisor of two endpoint values divides the offset gap. -/
theorem witness_divides_difference {n b a d : Nat} (hba : b < a)
    (han : a < n) (hdb : d ∣ n - b) (hda : d ∣ n - a) :
    d ∣ a - b := by
  have h := Nat.dvd_sub hdb hda
  have heq : (n - b) - (n - a) = a - b := by omega
  rwa [heq] at h

/-- Bundle freshness: every nontrivial divisor of a selected endpoint
value is new; no earlier selected endpoint value is divisible by it.
This is stronger than assigning one prime blocker to an owner. -/
theorem bundle_fresh {n k b c d : Nat} (hb : b ∈ sel n k)
    (hc : c ∈ sel n k) (hcb : c < b) (_hbn : b < n)
    (hd : 1 < d) (hdb : d ∣ n - b) : ¬ d ∣ n - c := by
  intro hdc
  have hcop := selected_pairwise hc hb hcb
  have hdvd : d ∣ Nat.gcd (n - b) (n - c) :=
    Nat.dvd_gcd hdb hdc
  rw [hcop] at hdvd
  have : d ≤ 1 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Owner arithmetic-progression blocking: once `b` is selected, every
later offset in a nontrivial divisor class of `n-b` is rejected. -/
theorem owner_blocks {n k b a d : Nat} (hb : b ∈ sel n k)
    (hba : b < a) (han : a < n) (hd : 1 < d)
    (hdb : d ∣ n - b) (hdgap : d ∣ a - b) :
    a ∉ sel n k := by
  intro ha
  have hda : d ∣ n - a := by
    have h := Nat.dvd_sub hdb hdgap
    have heq : (n - b) - (a - b) = n - a := by omega
    rwa [heq] at h
  have hcop := selected_pairwise hb ha hba
  have hdvd : d ∣ Nat.gcd (n - a) (n - b) :=
    Nat.dvd_gcd hda hdb
  rw [hcop] at hdvd
  have : d ≤ 1 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Selected offset gaps are coprime to both endpoint values. -/
theorem difference_coprime_left {n k b c : Nat} (hb : b ∈ sel n k)
    (hc : c ∈ sel n k) (hbc : b < c) (hcn : c < n) :
    Nat.gcd (c - b) (n - b) = 1 := by
  let d := Nat.gcd (c - b) (n - b)
  have hd1 : d ∣ c - b := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ n - b := Nat.gcd_dvd_right _ _
  have hd3 : d ∣ n - c := by
    have h := Nat.dvd_sub hd2 hd1
    have heq : (n - b) - (c - b) = n - c := by omega
    rwa [heq] at h
  have hcop := selected_pairwise hb hc hbc
  have hdvd : d ∣ Nat.gcd (n - c) (n - b) :=
    Nat.dvd_gcd hd3 hd2
  rw [hcop] at hdvd
  exact Nat.eq_one_of_dvd_one hdvd

theorem difference_coprime_right {n k b c : Nat} (hb : b ∈ sel n k)
    (hc : c ∈ sel n k) (hbc : b < c) (hcn : c < n) :
    Nat.gcd (c - b) (n - c) = 1 := by
  let d := Nat.gcd (c - b) (n - c)
  have hd1 : d ∣ c - b := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ n - c := Nat.gcd_dvd_right _ _
  have hd3 : d ∣ n - b := by
    have h := Nat.dvd_add hd2 hd1
    have heq : (n - c) + (c - b) = n - b := by omega
    rwa [heq] at h
  have hcop := selected_pairwise hb hc hbc
  have hdvd : d ∣ Nat.gcd (n - c) (n - b) :=
    Nat.dvd_gcd hd2 hd3
  rw [hcop] at hdvd
  exact Nat.eq_one_of_dvd_one hdvd

/-- Rough-offset forcing, stated with arbitrary nontrivial divisors so
no primality library is needed.  If every nontrivial divisor of `n-a`
exceeds `a` and does not divide the anchor value `n`, then `a` is
selected.  Prime endpoint values not dividing `n` are the basic case. -/
theorem rough_forced {n a : Nat} (ha : a < n)
    (hrough : ∀ d : Nat, d ∣ n - a → 1 < d → a < d ∧ ¬ d ∣ n) :
    a ∈ sel n (a + 1) := by
  apply mandatory_acceptance
  intro b hb
  by_cases hgoal : Nat.gcd (n - a) (n - b) = 1
  · exact hgoal
  · exfalso
    have hne := hgoal
    have hb_lt : b < a := mem_sel_lt hb
    have hpos : 0 < Nat.gcd (n - a) (n - b) := by
      apply Nat.gcd_pos_of_pos_left
      omega
    have hgt : 1 < Nat.gcd (n - a) (n - b) := by omega
    have hda : Nat.gcd (n - a) (n - b) ∣ n - a := Nat.gcd_dvd_left _ _
    have hdb : Nat.gcd (n - a) (n - b) ∣ n - b := Nat.gcd_dvd_right _ _
    have had : a < Nat.gcd (n - a) (n - b) := (hrough _ hda hgt).1
    have hdnot : ¬ Nat.gcd (n - a) (n - b) ∣ n := (hrough _ hda hgt).2
    by_cases hb0 : b = 0
    · subst hb0
      simp at hdb
      exact hdnot hdb
    · have hdvd : Nat.gcd (n - a) (n - b) ∣ a - b :=
        witness_divides_difference hb_lt ha hdb hda
      have hle : Nat.gcd (n - a) (n - b) ≤ a - b :=
        Nat.le_of_dvd (by omega) hdvd
      omega


/-- Core-only primality, sufficient for the prime-partition theorem. -/
def Prime (q : Nat) : Prop :=
  1 < q ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q

/-- Prime partition: every prime `q ≤ n` divides exactly one selected
endpoint value.  Existence is forced at offset `n-q`, whose endpoint value
is `q` itself; uniqueness is pairwise coprimality.  Thus the selected
bundles partition the primes up to `n`, with no prime left unclaimed and
none claimed twice. -/
theorem prime_partition {n q : Nat} (hq : Prime q) (hqn : q ≤ n) :
    ∃ b ∈ sel n n, q ∣ n - b ∧
      ∀ c ∈ sel n n, q ∣ n - c → c = b := by
  have hq1 : 1 < q := hq.1
  have hex : ∃ b ∈ sel n n, q ∣ n - b := by
    by_cases hqn' : q = n
    · subst hqn'
      refine ⟨0, ?_, ?_⟩
      · have h0 : 0 ∈ sel q 1 := by
          apply mem_sel_succ.mpr
          right
          exact ⟨rfl, by intro b hb; simp [sel] at hb⟩
        exact sel_mono (by omega) 0 h0
      · simp
    · have ha : n - q < n := by omega
      by_cases hsel : n - q ∈ sel n n
      · refine ⟨n - q, hsel, ?_⟩
        have heq : n - (n - q) = q := by omega
        rw [heq]
        exact Nat.dvd_refl q
      · have hw := rejected_witness ha ha hsel
        match hw with
        | ⟨b, hb, hba, hgt⟩ =>
            refine ⟨b, sel_mono (by omega : n - q ≤ n) b hb, ?_⟩
            have hdvd : Nat.gcd (n - (n - q)) (n - b) ∣ q := by
              have heq : n - (n - q) = q := by omega
              simpa [heq] using Nat.gcd_dvd_left (n - (n - q)) (n - b)
            match hq.2 _ hdvd with
            | Or.inl h1 => omega
            | Or.inr hqq =>
                have h2 := Nat.gcd_dvd_right (n - (n - q)) (n - b)
                rwa [hqq] at h2
  match hex with
  | ⟨b, hb, hqb⟩ =>
      refine ⟨b, hb, hqb, ?_⟩
      intro c hc hqc
      by_cases hcb : c = b
      · exact hcb
      · exfalso
        by_cases hlt : c < b
        · have hcop := selected_pairwise hc hb hlt
          have hdvd : q ∣ Nat.gcd (n - b) (n - c) :=
            Nat.dvd_gcd hqb hqc
          rw [hcop] at hdvd
          have : q ≤ 1 := Nat.le_of_dvd (by omega) hdvd
          omega
        · have hlt' : b < c := by omega
          have hcop := selected_pairwise hb hc hlt'
          have hdvd : q ∣ Nat.gcd (n - c) (n - b) :=
            Nat.dvd_gcd hqc hqb
          rw [hcop] at hdvd
          have : q ≤ 1 := Nat.le_of_dvd (by omega) hdvd
          omega

/-- Positive, falsifier, and boundary controls for `n = 10`.
Selected offsets below `10` are `0, 1, 3, 9`; offset `5` is blocked
by the anchor divisor `5`, while rough offset `9` is forced. -/
theorem controls_n10 :
    sel 10 10 = [0, 1, 3, 9] ∧
    5 ∉ sel 10 10 ∧
    9 ∈ sel 10 10 := by
  decide

theorem boundary_n2 : sel 2 2 = [0, 1] := by
  decide

#print axioms selected_pairwise
#print axioms rejected_witness
#print axioms bundle_fresh
#print axioms owner_blocks
#print axioms difference_coprime_left
#print axioms difference_coprime_right
#print axioms rough_forced
#print axioms prime_partition
#print axioms controls_n10

end Erdos460Final
