-- SPDX-License-Identifier: MIT
import Hybrid
namespace Erdos460.Threshold
open Acquisition ForcedDescent

private theorem first {n : ℕ} {S : ℕ → Prop} (hs : Greedy n S)
    (hn : 1 < n) (hcop : Nat.Coprime (n-1) n) : S 1 := by
  apply (hs 1).mpr
  refine ⟨hn,?_⟩
  intro a ha _
  have : a = 0 := by omega
  subst a
  rw [Nat.sub_zero]
  exact hcop

/-- Reversing the switch while insisting on the same witness fails. At 43, label 5 takes out rough target 8
and later takes out greedy target 38, despite both passing their old prefixes. -/
theorem reversed_switch {S : ℕ → Prop} (h : Greedy 43 S) :
    43 % 5 = 3 ∧ 5 ∣ 43-8 ∧ Nat.Coprime (43-8) 43 ∧ ¬ Forced 43 8 ∧
    owner 43 S 5 = 18 ∧ OpenAt 43 43 S 8 38 ∧ 5 ∣ 43-38 ∧ ¬ S 38 := by
  have one := first h (by decide) (by decide)
  have before (a : ℕ) (sa : S a) :
      a = 1 ∨ Nat.Coprime 42 (43-a) :=
    if e : a = 1 then Or.inl e else Or.inr (greedy_pairwise h one sa (Ne.symm e))
  have test : ∀ a < 18, a = 1 ∨ Nat.Coprime 42 (43-a) → Nat.Coprime 25 (43-a) := by
    decide
  have s18 : S 18 := (h 18).mpr ⟨by decide,fun a ha sa => test a ha (before a sa)⟩
  have p5 : Acquisition.Prime 5 := by
    refine ⟨by decide,?_⟩
    intro d hd
    have le := Nat.le_of_dvd (by decide : 0 < 5) hd
    exact (by decide : ∀ d < 6, d ∣ 5 → d = 1 ∨ d = 5) d (by omega) hd
  refine ⟨rfl,by decide,by decide,fun h8 => h8.2.2 5 (by decide) (by decide) (by decide),
    (owner_spec h p5 (by decide : 18 < 43)).mpr ⟨s18,by decide⟩,?_,by decide,?_⟩
  · intro a ha sa
    have check : ∀ a < 9, a = 1 ∨ Nat.Coprime 42 (43-a) → Nat.Coprime 5 (43-a) := by decide
    exact check a (by omega) (before a (sa.resolve_right (by decide)))
  · intro s38
    exact (by decide : ¬ Nat.Coprime 5 25) (greedy_pairwise h s38 s18 (by decide))

/-- An owner excluded by a different factor. 70 and 65 share 5, but later
open 49 rules out 70 via 7. Thus the immediate conflict cannot erase 65. -/
theorem cross_factor {S : ℕ → Prop} (h : Greedy 73 S) :
    OpenAt 73 73 S 8 24 ∧ 5 ∣ 73-3 ∧ 5 ∣ 73-8 ∧
      7 ∣ 73-3 ∧ 7 ∣ 73-24 ∧ S 8 ∧ ¬ Forced 73 8 := by
  have one := first h (by decide) (by decide)
  have live : OpenAt 73 73 S 8 24 := by
    intro a ha ha'
    have test : ∀ a < 9, a = 1 ∨ Nat.Coprime 72 (73-a) → Nat.Coprime 49 (73-a) := by decide
    apply test a (by omega)
    by_cases e : a = 1
    · exact .inl e
    exact .inr (greedy_pairwise h one (ha'.resolve_right (by decide)) (Ne.symm e))
  refine ⟨live,by decide,by decide,by decide,by decide,?_,
    fun h8 => h8.2.2 5 (by decide) (by decide) (by decide)⟩
  apply (h 8).mpr
  refine ⟨by decide,?_⟩
  intro a ha sa
  have test : ∀ a < 8, Nat.Coprime 49 (73-a) → Nat.Coprime 65 (73-a) := by decide
  exact test a ha (live a ha.le (.inl sa))

end Erdos460.Threshold
