module
prelude
public import Smooth

/-! An elementary uniform divergence argument for integer-scaled reciprocal
weights of the primes. No analytic number theory or real limits as inputs. -/
@[expose] public section
namespace Erdos460.Acquisition.OddCore

theorem tail (L : Nat) : ∃ D, ∀ K, D≤K → K ≤ 16*units (sources L) K D := by
  let m := 8*2^L
  have hpos : 0<m := Nat.mul_pos (by decide) (Nat.two_pow_pos L)
  refine ⟨2^m,?_⟩
  intro K hk
  have hu := rows_mono (P:=allRows) (Q:=smooth (2^m)) K (2^m)
    (fun _ ha hb _ p _ hd => Nat.le_trans (Nat.le_of_dvd ha hd) hb)
  have hv := large_cost L m K (2^m)
  have hw := (harmonic_bounds K m).2 hk
  have he : m*K = 8*(2^L*K) := Nat.mul_assoc _ _ _
  have hx := Nat.mul_le_mul_right (units (sources L) K (2^m)) (show m+1≤2*m by omega)
  rw [Nat.mul_assoc] at hx
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [Nat.mul_left_comm m 16]
  omega

theorem empty_sources {x L : Nat} (K : Nat) (h : x≤L) :
    units (sources L) K x = 0 := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have hh : ¬sources L (x+1) := fun hs => (Nat.not_lt_of_le h) hs.1
    rw [units,ite_eq_right hh,ih (by omega)]

theorem append_sources (c D K x : Nat) (h : D≤x) :
    units (sources c) K D + units (sources (max c D)) K x ≤
    units (sources c) K x := by
  induction x with
  | zero =>
    have hd : D=0 := by omega
    subst D; simp [units]
  | succ x ih =>
    by_cases e : D=x+1
    · rw [empty_sources (L:=max c D) (x:=x+1) K (by omega),Nat.add_zero,e]
      exact Nat.le_refl _
    have hi := ih (by omega)
    simp only [units]
    split
    · rename_i hp
      have hmax := hp.1
      have hc : sources c (x+1) := ⟨by omega,hp.2⟩
      rw [ite_eq_left hc]
      omega
    · omega

theorem many (c j : Nat) : ∃ D, ∀ K, D≤K → j*K ≤ 16*units (sources c) K D := by
  induction j with
  | zero => exact ⟨0,fun K _ => by simp⟩
  | succ j ih =>
    obtain ⟨D,hd⟩ := ih
    obtain ⟨E,he⟩ := tail (max c D)
    refine ⟨max D E,?_⟩
    intro K hk
    have h₁ := hd K (by omega)
    have h₂ := he K (by omega)
    have h₃ := append_sources c D K (max D E) (by omega)
    have h₄ := mono (sources (max c D)) K (show E≤max D E by omega)
    rw [Nat.succ_mul]
    omega

/-- Arbitrarily high lower bounds in all profiles with the given centre and
sufficiently large cutoff. The final sum extends all the way to n - 1.
The upper bound on rough mass extends only to B. -/
theorem family_divergence (c T : Nat) : ∃ L, ∀ B n, L≤B → Profile c B n → ∀ K, B≤K →
    units (roughAfter n c) (3*K) B ≤ 3*K ∧
    T*(3*K) ≤ units (properChosen n) (3*K) B ∧
    T*(3*K) ≤ units (selected n) (3*K) (n-1) := by
  obtain ⟨D,hd⟩ := many c (48*T)
  refine ⟨c+2*D,?_⟩
  intro B n hB h K hk
  have hh := hd K (by omega)
  rw [Nat.mul_assoc] at hh
  have hw := (weighted h K D hB).2
  have hm := rows_mono (P:=properChosen n) (Q:=selected n) (3*K) B (fun _ _ _ hp => hp.1)
  have hn := h.lt
  have ht := mono (selected n) (3*K) (show B≤n-1 by omega)
  refine ⟨rough_bound h _,?_⟩
  rw [Nat.mul_left_comm T 3]
  omega

#print axioms tail
#print axioms many
#print axioms family_divergence
end Erdos460.Acquisition.OddCore
