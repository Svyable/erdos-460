module
public import ProblemSpec

@[expose] public section

namespace Erdos460.Recovery
open Finset

/-- Before testing p, no smaller prime has hit the offset a. -/
def Clear (n a p : ℕ) : Prop :=
  ∀ q < p, q.Prime → ¬ a ≡ n [MOD q]

/-- The least-blocker word, in threshold form. At a we stop at a+1,
so a rough offset emits no label. -/
def SameWord (D n m : ℕ) : Prop :=
  ∀ a, 1 ≤ a → a ≤ D → ∀ p ≤ a + 1, Clear n a p ↔ Clear m a p

theorem clear_iff_rough {n a : ℕ} (ha : a ≤ n) :
    Clear n a (a + 1) ↔ Rough (n - a) a := by
  constructor
  · intro h
    right
    intro q hq hd
    exact lt_of_not_ge fun hle =>
      h q (by omega) hq ((Nat.modEq_iff_dvd' ha).mpr hd)
  · intro h q hqa hq he
    have hd := (Nat.modEq_iff_dvd' ha).mp he
    rcases h with h | h
    · rw [h] at hd
      exact hq.ne_one (Nat.dvd_one.mp hd)
    · exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hqa)) (h q hq hd)

/-- The local residue constraints read off from one fixed word. A test
masked by a smaller prime contributes no constraint at all. -/
def Allows (D n p r : ℕ) : Prop :=
  ∀ a, 1 ≤ a → a ≤ D → p ≤ a → Clear n a p →
    (a ≡ n [MOD p] ↔ a ≡ r [MOD p])

private theorem clear_step {a n p : ℕ} :
    Clear n a (p + 1) ↔ Clear n a p ∧ (p.Prime → ¬ a ≡ n [MOD p]) := by
  constructor
  · intro h
    exact ⟨fun q hq => h q (by omega), h p (by omega)⟩
  · rintro ⟨h, hp⟩ q hq
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hlt | rfl
    · exact h q hlt
    · exact hp

theorem sameWord_iff {D n m : ℕ} :
    SameWord D n m ↔ ∀ p ≤ D, p.Prime → Allows D n p m := by
  constructor
  · intro h p _ hp a ha had hpa hc
    have hc' := (h a ha had p (by omega)).mp hc
    have e := h a ha had (p+1) (by omega)
    simpa only [clear_step, hc, hc', hp, true_implies, true_and, not_iff_not] using e
  · intro h a ha had p
    induction p with
    | zero => exact fun _ => iff_of_true (fun _ hq => by omega) (fun _ hq => by omega)
    | succ p ih =>
      intro hpa
      rw [clear_step, clear_step, ← ih (by omega)]
      apply and_congr_right
      intro hc
      exact forall_congr' fun hp =>
        not_congr (h p (by omega) hp a ha had (by omega) hc)

private theorem crt_late (D L : ℕ) (r : ℕ → ℕ) :
    ∃ m > L, ∀ p ≤ D, p.Prime → m ≡ r p [MOD p] := by
  let P := (range (D+1)).filter Nat.Prime
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset r (fun p => p) P
    (fun p h => (hp p h).ne_zero)
    (fun p h q k hne => (Nat.coprime_primes (hp p h) (hp q k)).mpr hne)
  let M := ∏ p ∈ P, p
  have hpos : 0 < M := prod_pos fun p h => (hp p h).pos
  refine ⟨b + M * (L+1), ?_, ?_⟩
  · have hh := Nat.mul_le_mul_right (L+1) (show 1 ≤ M from hpos)
    omega
  · intro p hpd hpr
    have h : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hpr⟩
    have hd : p ∣ M := dvd_prod_of_mem (fun p => p) h
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hd (L+1))).trans (hb p h)

/-- Every simultaneous choice of locally allowed residues occurs arbitrarily
late, with the *entire* least-blocker word unchanged. -/
theorem realize_word {D n : ℕ} (L : ℕ) (r : ℕ → ℕ)
    (hr : ∀ p ≤ D, p.Prime → Allows D n p (r p)) :
    ∃ m > L, SameWord D n m ∧ ∀ p ≤ D, p.Prime → m ≡ r p [MOD p] := by
  obtain ⟨m, hm, he⟩ := crt_late D L r
  refine ⟨m, hm, sameWord_iff.mpr ?_, he⟩
  intro p hpd hp a ha had hpa hc
  rw [hr p hpd hp a ha had hpa hc]
  exact ⟨fun h => h.trans (he p hpd hp).symm, fun h => h.trans (he p hpd hp)⟩

/-- One visible occurrence determines the entire residue at p. -/
def Visible (D n p : ℕ) : Prop :=
  p.Prime ∧ ∃ a, 1 ≤ a ∧ a ≤ D ∧ p ≤ a ∧ Clear n a p ∧ a ≡ n [MOD p]

theorem visible_product {D n m : ℕ} (h : SameWord D n m)
    (S : Finset ℕ) (hv : ∀ p ∈ S, Visible D n p) :
    n ≡ m [MOD ∏ p ∈ S, p] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert p S hnot ih =>
    rw [prod_insert hnot]
    obtain ⟨hp,a,ha,had,hpa,hc,he⟩ := hv p (mem_insert_self _ _)
    have hs : ∀ q ∈ S, Visible D n q := fun q hq => hv q (mem_insert_of_mem hq)
    have co : p.Coprime (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hs q hq).1).mpr (fun e => hnot (e.symm ▸ hq))
    apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    exact ⟨he.symm.trans ((sameWord_iff.mp h p (hpa.trans had) hp a ha had hpa hc).mp he),
      ih hs⟩

theorem bounded_recovery {D n m : ℕ} (h : SameWord D n m)
    (S : Finset ℕ) (hv : ∀ p ∈ S, Visible D n p)
    (hn : n < ∏ p ∈ S, p) (hm : m < ∏ p ∈ S, p) : n = m :=
  (visible_product h S hv).eq_of_lt_of_lt hn hm

#print axioms clear_iff_rough
#print axioms sameWord_iff
#print axioms realize_word
#print axioms visible_product
#print axioms bounded_recovery

end Erdos460.Recovery
