module
public import Finite

@[expose] public section
namespace Erdos460.RoughShiftTransport

theorem rough_mono_cutoff {m a b : ℕ} (hab : a ≤ b) (h : Rough m b) : Rough m a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr fun p hp hd ↦ hab.trans_lt (h p hp hd)

/-- A positive shift cannot create rough offsets past the shift itself:
translate back by the shift and weaken the rough cutoff. -/
theorem shifted_mem_roughSet_imp {P r m : ℕ} (hm : m < P)
    (h : m ∈ roughSet (P + r)) : m ∈ roughSet P := by
  classical
  unfold roughSet at *
  have hx := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hx.1).1, hm⟩,
    rough_mono_cutoff (by omega) hx.2⟩

/-- A rough offset lost by shifting the endpoint has a prime factor in the newly
sifted band. The same factor divides one of the integers just past the old endpoint. -/
theorem lost_offset_factor {P a r : ℕ} (ha : a < P) (hold : Rough (P - a) a)
    (hlost : ¬ Rough (P - a) (a + r)) :
    ∃ j ∈ Finset.Icc 1 r, (a + j).Prime ∧ a + j ∣ P + j := by
  classical
  have hne : P - a ≠ 1 := fun h ↦ hlost (Or.inl h)
  have hex : ∃ p, p.Prime ∧ p ∣ P - a ∧ p ≤ a + r := by
    by_contra hn
    apply hlost
    exact Or.inr fun p hp hd ↦ lt_of_not_ge fun hle ↦ hn ⟨p, hp, hd, hle⟩
  obtain ⟨p, hp, hd, hle⟩ := hex
  have hap : a < p := by
    rcases hold with h | h
    · exact (hne h).elim
    · exact h p hp hd
  let j := p - a
  have heq : a + j = p := by dsimp [j]; omega
  refine ⟨j, Finset.mem_Icc.mpr ?_, ?_, ?_⟩
  · dsimp [j]
    omega
  · rw [heq]
    exact hp
  · rw [heq]
    have hadd : (P - a) + p = P + j := by dsimp [j]; omega
    rw [← hadd]
    exact Nat.dvd_add hd (dvd_refl _)

/-- If the endpoint absorbs every prime through (Y), its rough positive offsets
apart from one are strictly beyond (Y). -/
theorem large_offset_of_small_primes_dvd {P a Y : ℕ} (ha : 2 ≤ a) (_haP : a < P)
    (hprim : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ P) (h : Rough (P - a) a) : Y < a := by
  by_contra! hay
  have ha1 : a ≠ 1 := by omega
  have hp : a.minFac.Prime := Nat.minFac_prime ha1
  have hda : a.minFac ∣ a := Nat.minFac_dvd a
  have hpa : a.minFac ≤ a := Nat.le_of_dvd (by omega) hda
  have hd : a.minFac ∣ P - a := Nat.dvd_sub (hprim _ hp (hpa.trans hay)) hda
  rcases h with he | hh
  · have hf : a.minFac ∣ 1 := he ▸ hd
    exact hp.ne_one (Nat.dvd_one.mp hf)
  · exact (not_lt_of_ge hpa) (hh _ hp hd)

/-- Moving the endpoint left can create a new rough offset only by dropping a
prime from the old cutoff. That prime divides an integer just before the old endpoint. -/
theorem gained_offset_factor {P a r : ℕ} (ha : a < P) (hr : r ≤ a)
    (hnew : Rough (P - a) (a - r)) (hfail : ¬ Rough (P - a) a) :
    ∃ j ∈ Finset.range r, (a - j).Prime ∧ a - j ∣ P - j := by
  classical
  have hne : P - a ≠ 1 := fun h ↦ hfail (Or.inl h)
  have hex : ∃ p, p.Prime ∧ p ∣ P - a ∧ p ≤ a := by
    by_contra hn
    apply hfail
    exact Or.inr fun p hp hd ↦ lt_of_not_ge fun hle ↦ hn ⟨p, hp, hd, hle⟩
  obtain ⟨p, hp, hd, hle⟩ := hex
  have hap : a - r < p := by
    rcases hnew with h | h
    · exact (hne h).elim
    · exact h p hp hd
  let j := a - p
  have heq : a - j = p := by dsimp [j]; omega
  refine ⟨j, Finset.mem_range.mpr ?_, ?_, ?_⟩
  · dsimp [j]
    omega
  · rwa [heq]
  · rw [heq]
    have hadd : (P - a) + p = P - j := by dsimp [j]; omega
    rw [← hadd]
    exact Nat.dvd_add hd (dvd_refl _)

end Erdos460.RoughShiftTransport

#print axioms Erdos460.RoughShiftTransport.shifted_mem_roughSet_imp
#print axioms Erdos460.RoughShiftTransport.lost_offset_factor
#print axioms Erdos460.RoughShiftTransport.large_offset_of_small_primes_dvd
#print axioms Erdos460.RoughShiftTransport.gained_offset_factor
#print axioms Erdos460.RoughShiftTransport.rough_mono_cutoff
