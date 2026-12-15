import GridCuts

set_option warningAsError true

namespace Erdos460.ComplementSieve
open Erdos460.Acquisition
open Finset

def selected47 (a : ℕ) : Prop :=
  a ∈ [0,1,2,4,6,10,16,18,28,30,34,36,40,46]

private theorem finite47 :
    ∀ d : Fin 47, selected47 d.val ↔
      ∀ a : Fin d.val, selected47 a.val →
        Nat.Coprime (47-d.val) (47-a.val) := by
  unfold selected47
  decide

theorem greedy47 : Greedy 47 selected47 := by
  intro d
  constructor
  · intro hd
    have hdn : d < 47 := by
      simp [selected47] at hd
      omega
    refine ⟨hdn,?_⟩
    intro a ha hsa
    exact ((finite47 ⟨d,hdn⟩).mp hd) ⟨a,ha⟩ hsa
  · rintro ⟨hd,hprev⟩
    apply (finite47 ⟨d,hd⟩).mpr
    intro a hsa
    exact hprev a.val a.isLt hsa

noncomputable def tau47 := owner 47 selected47

theorem ledger47 : Ledger 47 tau47 :=
  schedule_to_ledger (greedy_to_schedule greedy47)

private theorem owner2 : tau47 2 = 1 :=
  (owner_spec greedy47 ((prime_bridge 2).mpr (by decide)) (by decide)).mpr
    ⟨by unfold selected47; decide,by decide⟩

private theorem owner3 : tau47 3 = 2 :=
  (owner_spec greedy47 ((prime_bridge 3).mpr (by decide)) (by decide)).mpr
    ⟨by unfold selected47; decide,by decide⟩

theorem delayed_target47 : tau47 7 = 40 :=
  (owner_spec greedy47 ((prime_bridge 7).mpr (by decide)) (by decide)).mpr
    ⟨by unfold selected47; decide,by decide⟩

/-- A genuine delayed target: p=7, j=0, a=5, Z=2, R=1.
The unmasked graph has a legal edge to owner 1 that the exact
high-band mask excludes. -/
theorem mask_strict47 :
    slotNeighborhood 47 tau47 2 1 7 0 ⊆ ({⟨2,by decide⟩} : Finset (Fin 47)) ∧
      ¬ maskedNeighborhood 47 tau47 5 (fun _ => True) ⊆
        ({⟨2,by decide⟩} : Finset (Fin 47)) := by
  rw [slot_neighborhood_eq ((prime_bridge 7).mpr (by decide)) (by decide)]
  constructor
  · intro b hb
    obtain ⟨_,_,q,hq,hal,hd,ht⟩ := mem_maskedNeighborhood.mp hb
    have hqlo := hal.2.1
    have hqhi : q < 7 := by have := hal.2.2; omega
    have hqs : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
    have hq3 : q = 3 := by
      rcases hqs with h | h | h | h
      · exact h
      · subst q
        exact False.elim ((by decide : ¬ (4:ℕ).Prime) ((prime_bridge 4).mp hq))
      · subst q
        exact False.elim ((by decide : ¬ (5:ℕ) ∣ 42) hd)
      · subst q
        exact False.elim ((by decide : ¬ (6:ℕ).Prime) ((prime_bridge 6).mp hq))
    subst q
    rw [owner3] at ht
    apply Finset.mem_singleton.mpr
    exact Fin.ext ht.symm
  · intro h
    have hb : (⟨1,by decide⟩ : Fin 47) ∈
        maskedNeighborhood 47 tau47 5 (fun _ => True) :=
      mem_maskedNeighborhood.mpr ⟨by decide,by decide,2,
        (prime_bridge 2).mpr (by decide),trivial,by decide,owner2⟩
    have he := Finset.mem_singleton.mp (h hb)
    have hv := congrArg Fin.val he
    change (1:ℕ) = 2 at hv
    omega

/-- An over-wide freeze is false on that same actual delayed row:
q=3 was acquired at 2, between the frozen cutoff 1 and hit 5. -/
theorem wide_freeze_fails47 :
    Nat.Coprime 42 (labelProduct 47 tau47 0 1 (highMask 2 1 7) (fun _ => True)) ∧
      ¬ Nat.Coprime 42
        (labelProduct 47 tau47 0 5 (highMask 2 1 7) (fun _ => True)) := by
  change Nat.Coprime (47-5) _ ∧ ¬ Nat.Coprime (47-5) _
  constructor
  · rw [sift_iff (by decide : 5 < 47)]
    rintro ⟨q,hq,hal,hd,hpos,hl,ht,hpool⟩
    omega
  · rw [sift_iff (by decide : 5 < 47)]
    intro h
    apply h
    exact ⟨3,(prime_bridge 3).mpr (by decide),by unfold highMask; decide,by decide,
      by rw [owner3]; decide,by omega,by rw [owner3]; decide,trivial⟩

/-- The exact grid cutoff is 3; it does retain q=3's owner at 2. -/
theorem correct_grid47 :
    ¬ Nat.Coprime 42
      (labelProduct 47 tau47 0 (gridStart 2 5) (highMask 2 1 7) (fun _ => True)) := by
  change ¬ Nat.Coprime (47-5) _
  rw [← sift_freeze ledger47 (by decide : 5 < 47)
    (grid_distance 2 5).1
    (fun q _ hal _ => lt_of_le_of_lt (grid_distance 2 5).2 hal.2.1)]
  exact wide_freeze_fails47.2

#print axioms greedy47
#print axioms ledger47
#print axioms delayed_target47
#print axioms mask_strict47
#print axioms wide_freeze_fails47
#print axioms correct_grid47
end Erdos460.ComplementSieve

