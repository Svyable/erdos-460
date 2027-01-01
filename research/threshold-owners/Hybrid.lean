-- SPDX-License-Identifier: MIT
import Threshold
set_option autoImplicit false
namespace Erdos460.Threshold
open Finset Acquisition ForcedDescent
open Acquisition (Prime)

variable {I P : Finset ℕ} {u : ℕ → ℕ} {T : ℕ → Finset ℕ}
  {n c : ℕ} {S : ℕ → Prop}

/-- Below the switch read actual greedy acceptance. Above it insist on self-roughness. -/
def Win (n c : ℕ) (S : ℕ → Prop) (d : ℕ) : Prop :=
  if d ≤ c then S d else Forced n d

/-- Freeze the prefix separately at each left endpoint. Always include offset zero.
For a late target, test every earlier offset through the left endpoint. -/
def OpenAt (n c : ℕ) (S : ℕ → Prop) (L d : ℕ) : Prop :=
  ∀ a ≤ L, (S a ∨ c < d) → Nat.Coprime (n-d) (n-a)

/-- A possible early owner must clear the old greedy prefix and be compatible
with every later open target, even a later target that is itself rejected. -/
def Possible (n c : ℕ) (S : ℕ → Prop) (I : Finset ℕ) (u : ℕ → ℕ)
    (T : ℕ → Finset ℕ) (i p d : ℕ) : Prop :=
  p ∣ n-d ∧ ∃ a, u i < a ∧ a < d ∧ p ∣ n-a ∧
    (d ≤ c → OpenAt n c S (u i) a ∧
      ∀ j ∈ I, i < j → ∀ e ∈ T j, Nat.Coprime (n-e) (n-a))

/-- Use the true owner if acquired by the switch, and first residue otherwise. -/
noncomputable def clock (n c : ℕ) (S : ℕ → Prop) (p : ℕ) : ℕ :=
  if owner n S p ≤ c then owner n S p else n % p

theorem residue_le {p a : ℕ} (ha : a < n) (h : p ∣ n-a) : n % p ≤ a := by
  obtain ⟨k,hk⟩ := h
  have eq : n = a + k * p := by rw [Nat.mul_comm]; omega
  rw [eq,Nat.add_mul_mod_self_right]
  exact Nat.mod_le _ _

theorem late_witness {d L : ℕ} (hd : d < n) (hl : L < d) (hc : c < d)
    (hop : OpenAt n c S L d) (hbad : ¬ Forced n d) :
    ∃ p, Acquisition.Prime p ∧ p ≤ d ∧ p ∣ n-d ∧ L < n%p ∧ n%p < d ∧ p ∣ n-n%p := by
  have hf := (forced_iff_rough (by omega : 0 < d) hd).not.mp hbad
  push Not at hf
  obtain ⟨p,hp,hpd,hle⟩ := hf
  have hp2 := hp.1
  have hm := Nat.mod_lt n (by omega : 0 < p)
  have div : p ∣ n-n%p := by
    refine ⟨n/p, ?_⟩
    have := Nat.mod_add_div n p
    omega
  refine ⟨p, hp, hle, hpd, ?_, by omega, div⟩
  by_contra! small
  exact Nat.not_coprime_of_dvd_of_dvd hp2 hpd div (hop _ small (.inr hc))

/-- A single global charge system works even across the change of convention.
P only has to contain candidate prime labels on the tested translates. -/
theorem hybrid_charges (hs : Greedy n S) (hu : Monotone u)
    (targets : ∀ i ∈ I, ∀ d ∈ T i, Inside u i d ∧ d < n ∧ OpenAt n c S (u i) d)
    (labels : ∀ i ∈ I, ∀ d ∈ T i, ∀ p, Acquisition.Prime p → p ≤ d → p ∣ n-d → p ∈ P) :
    Charges I P u (clock n c S) T (Win n c S) (Possible n c S I u T) := by
  intro i hi d hd lose
  obtain ⟨⟨lo,up⟩,dn,op⟩ := targets i hi d hd
  by_cases early : d ≤ c
  · have rej : ¬ S d := by simpa [Win,early] using lose
    have hf := (greedy_iff_fresh hs d).not.mp rej
    unfold Fresh at hf
    have hf' := (not_and.mp hf) dn
    push Not at hf'
    obtain ⟨p,hp,hdp,hlt⟩ := hf'
    let a := owner n S p
    have ad : a < d := hlt
    obtain ⟨sa,hpa⟩ := (owner_spec hs hp (show a < n by omega)).mp rfl
    have low : u i < a := by
      by_contra! le
      exact Nat.not_coprime_of_dvd_of_dvd hp.1 hdp hpa (op a le (.inl sa))
    have pd : p ≤ d := by
      have dvd := Nat.dvd_sub hpa hdp
      rw [show n-a-(n-d) = d-a by omega] at dvd
      have := Nat.le_of_dvd (by omega : 0 < d-a) dvd
      omega
    have eq : clock n c S p = a := ite_eq_left (show a ≤ c by omega)
    refine ⟨p,labels i hi d hd p hp pd hdp,eq.symm ▸ (show Inside u i a from ⟨low,by omega⟩),
      hdp,a,low,ad,hpa,fun _ => ⟨?_,?_⟩⟩
    · intro b hb hb'
      exact ((hs a).mp sa).2 b (by omega) (hb'.resolve_right (by omega))
    · intro j hj hij e he
      have hle := hu (show i+1 ≤ j from hij)
      exact (targets j hj e he).2.2 a (by omega) (.inl sa)
  · have bad : ¬ Forced n d := by simpa [Win,early] using lose
    obtain ⟨p,hp,pd,hdp,low,rd,hpr⟩ := late_witness dn lo (by omega) op bad
    refine ⟨p,labels i hi d hd p hp pd hdp,?_,hdp,n%p,low,rd,hpr,fun h => (early h).elim⟩
    unfold clock Inside
    split
    · rename_i h
      have ho := (owner_spec hs hp (show owner n S p < n by omega)).mp rfl
      have := residue_le (by omega : owner n S p < n) ho.2
      omega
    · omega

end Erdos460.Threshold
