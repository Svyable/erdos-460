module
prelude
public import PrimeObstruction
public import Init.WFTactics
@[expose] public section
namespace Erdos460.Acquisition
/- Construction and uniqueness from AcquisitionFixedPoint.lean, MIT. -/
def selected (n d : Nat) : Prop :=
  d < n ∧ ∀ a, (ha : a < d) → selected n a → Nat.Coprime (n-d) (n-a)
termination_by d

theorem selected_greedy (n : Nat) : Greedy n (selected n) := by
  intro d
  rw [selected]

theorem greedy_unique {n : Nat} {S T : Nat → Prop} (hS : Greedy n S)
    (hT : Greedy n T) : S = T := by
  funext d
  apply propext
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rw [hS d,hT d]
    constructor
    · rintro ⟨hd,h⟩
      exact ⟨hd,fun a ha ht => h a ha ((ih a ha).mpr ht)⟩
    · rintro ⟨hd,h⟩
      exact ⟨hd,fun a ha hs => h a ha ((ih a ha).mp hs)⟩

end Erdos460.Acquisition

namespace Erdos460.Acquisition.OddCore

/-- The same concrete scan realizes the rough and proper formulas.
All offsets are strictly below the endpoint since B < n. -/
theorem actual {c : Nat} (hc : c=271129 ∨ c=271577) (B N : Nat) :
    ∃ n, N<n ∧ B<n ∧ 2 ∣ n ∧
      (∀ t, Prime t → c<t → t≤B → ¬ t ∣ n ∧ ∃ q, Prime q ∧ q ∣ n-t ∧ 2*q<t) ∧
      (∀ a, c<a → a≤B →
        (selected n a ∧ ¬ProperAt n a ↔ ∃ k : Nat, 0<k ∧ a=c+2^k)) ∧
      (∀ a, 3*c<a → a≤B →
        (selected n a ∧ ProperAt n a ↔ ∃ p, Prime p ∧ c<p ∧ a=c+2*p)) ∧
      (∀ S, Greedy n S → S=selected n) := by
  obtain ⟨n,hn,h,hp,_⟩ := simultaneous hc B N
  exact ⟨n,hn,h.lt,h.even,hp,
    fun _ => selected_rough_iff h (selected_greedy n),
    fun _ => selected_proper_iff h (selected_greedy n),
    fun _ g => greedy_unique g (selected_greedy n)⟩

#print axioms actual
end Erdos460.Acquisition.OddCore
