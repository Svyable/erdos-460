module
public import Finite

@[expose] public section

/-!
# Same-endpoint shift owner certificates

The actual greedy rule has a finite prime witness for every rejected
candidate. A shift divisible by a prime cannot carry that prime across
two selected endpoints. After excluding common shift factors, every
disagreement has a blocker outside the shift wheel. If its prime exceeds
the shift, its owner was already present before both candidate offsets.

These are finite structural bounds, not a proof of divergent rough or
full mass or of approximate stationarity in the actual greedy process.
-/

namespace Erdos460.GreedyShiftOwner

/-- A rejected valid translate is blocked by the initial zero or by a
previously selected translate with a common prime. -/
theorem rejection_prime {b : Bool} {n m : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hm : m ∈ Finset.Ico 1 n) (hnot : m ∉ A) :
    ∃ p, p.Prime ∧ p ∣ m ∧
      ((b = true ∧ p ∣ n) ∨ ∃ w ∈ A, m < w ∧ p ∣ w) := by
  classical
  by_contra h
  apply hnot
  apply hG.2.2 m hm
  · intro hb
    by_contra hc
    obtain ⟨p, hp, hpm, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact h ⟨p, hp, hpm, Or.inl ⟨hb, hpn⟩⟩
  · intro w hw hmw
    by_contra hc
    obtain ⟨p, hp, hpm, hpw⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact h ⟨p, hp, hpm, Or.inr ⟨w, hw, hmw, hpw⟩⟩

/-- An actual selected pair has no common prime dividing its shift. -/
theorem both_selected_coprime_shift {b : Bool} {n m t h : ℕ}
    {A : Finset ℕ} (hG : Greedy b n A) (hm : m ∈ A) (ht : t ∈ A)
    (he : m = t + h) (hh : 0 < h) : Nat.Coprime m h := by
  by_contra hc
  obtain ⟨p, hp, hpm, hph⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hpt := Nat.dvd_sub hpm hph
  rw [show m-h=t by omega] at hpt
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpm, hpt⟩)
    (hG.1.2 hm ht (by omega))

/-- For a shift prime shared with a selected earlier endpoint, the only
selected owner is that endpoint itself. -/
theorem shared_blocker_is_self {b : Bool} {n m t h p w : ℕ}
    {A : Finset ℕ} (hG : Greedy b n A) (hm : m ∈ A) (hw : w ∈ A)
    (he : m = t+h) (hp : p.Prime) (hpt : p ∣ t)
    (hph : p ∣ h) (hpw : p ∣ w) : w = m := by
  have hpm : p ∣ m := by rw [he]; exact Nat.dvd_add hpt hph
  by_contra hne
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpw, hpm⟩)
    (hG.1.2 hw hm hne)

/-- A rejecting prime larger than the shift must belong to an owner
strictly earlier than both offsets (larger translated integer). -/
theorem large_owner_precedes {m t h p w : ℕ}
    (he : m = t + h) (hph : h < p) (htw : t < w)
    (hpt : p ∣ t) (hpw : p ∣ w) : m < w := by
  have hgap := Nat.dvd_sub hpw hpt
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt htw) hgap
  omega

/-- After masking common shift factors, rejection at either endpoint
has an actual owner prime not dividing the shift. -/
theorem masked_rejection {b : Bool} {n m t h r : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (he : m=t+h) (hcop : Nat.Coprime m h)
    (hr : r=m ∨ r=t) (hrange : r ∈ Finset.Ico 1 n) (hnot : r ∉ A) :
    ∃ p, p.Prime ∧ p ∣ r ∧ ¬ p ∣ h ∧
      ((b=true ∧ p ∣ n) ∨ ∃ w ∈ A, r < w ∧ p ∣ w) := by
  obtain ⟨p, hp, hpr, hblock⟩ := rejection_prime hG hrange hnot
  refine ⟨p, hp, hpr, ?_, hblock⟩
  intro hph
  have hpm : p ∣ m := by
    rcases hr with hre | hre
    · simpa only [hre] using hpr
    · have hpt : p ∣ t := by simpa only [hre] using hpr
      rw [he]
      exact Nat.dvd_add hpt hph
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpm, hph⟩) hcop

end Erdos460.GreedyShiftOwner

#print axioms Erdos460.GreedyShiftOwner.rejection_prime
#print axioms Erdos460.GreedyShiftOwner.both_selected_coprime_shift
#print axioms Erdos460.GreedyShiftOwner.shared_blocker_is_self
#print axioms Erdos460.GreedyShiftOwner.large_owner_precedes
#print axioms Erdos460.GreedyShiftOwner.masked_rejection
