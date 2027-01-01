module
prelude
public import Dyadic

/-! An elementary proof with integer weights. When a new prime r enters the
support, divide every newly admitted integer by r. The new quotients are
distinct, with unchanged upper bound on their prime factors. -/
@[expose] public section
namespace Erdos460.Acquisition.OddCore

def smooth (r a : Nat) := ∀ p, Prime p → p ∣ a → p≤r

theorem new_prime {r a : Nat} (h : smooth (r+1) a) (hn : ¬ smooth r a) :
    Prime (r+1) ∧ (r+1) ∣ a := by
  apply Classical.byContradiction
  intro hbad
  apply hn
  intro p hp hd
  have := h p hp hd
  by_cases e : p=r+1
  · subst p; exact False.elim (hbad ⟨hp,hd⟩)
  · omega

theorem step (r K D : Nat) :
    units (smooth (r+1)) K D ≤ units (smooth r) K D +
      units (smooth (r+1)) (K/(r+1)) (D/(r+1)) := by
  induction D with
  | zero => simp [units]
  | succ D ih =>
    have hm := mono (smooth (r+1)) (K/(r+1))
      (show D/(r+1) ≤ (D+1)/(r+1) by apply (Nat.le_div_iff_mul_le (by omega)).mpr; exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_succ _))
    simp only [units]
    split
    · rename_i h
      split
      · omega
      · rename_i hn
        obtain ⟨_,hd⟩ := new_prime h hn
        obtain ⟨t,ht⟩ := hd
        cases t with
        | zero => simp at ht
        | succ t =>
          have he : (D+1)/(r+1)=t+1 := by
            rw [ht,Nat.mul_div_cancel_left _ (by omega)]
          have hq : smooth (r+1) (t+1) := by
            intro p hp hpd
            exact h p hp (Nat.dvd_trans hpd ⟨r+1,by rw [ht,Nat.mul_comm]⟩)
          have hlt : D/(r+1) < t+1 := by
            apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
            rw [Nat.mul_comm]
            omega
          have hl := mono (smooth (r+1)) (K/(r+1)) (Nat.le_of_lt_succ hlt)
          have hdv : K/(D+1) = K/(r+1)/(t+1) := by rw [Nat.div_div_eq_div_mul,ht]
          rw [he,units,ite_eq_left hq]
          omega
    · omega

theorem base_bound (K D : Nat) : units (smooth 0) K D ≤ K := by
  induction D with
  | zero => simp [units]
  | succ D ih =>
    rw [units]
    split
    · rename_i hs
      by_cases he : D=0
      · subst D; simp [units]
      obtain ⟨p,hp,hd⟩ := prime_factor (show 1 < D+1 by omega)
      have := hs p hp hd
      have := hp.1
      omega
    · omega

theorem skip_step {r : Nat} (K D : Nat) (hr : ¬ Prime (r+1)) :
    units (smooth (r+1)) K D ≤ units (smooth r) K D := by
  apply rows_mono
  intro a _ _ hs
  apply Classical.byContradiction
  intro hn
  exact hr (new_prime hs hn).1

theorem smooth_bound (r K D : Nat) : units (smooth r) K D ≤ 2^r*K := by
  induction r with
  | zero => simpa using base_bound K D
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^r) 2, Nat.mul_assoc]
    by_cases hp : Prime (r+1)
    · have h := step r K D
      have h2 := doubled_units (smooth (r+1)) K D (r+1) hp.1
      have h3 := mono (smooth (r+1)) (K/(r+1)) (Nat.div_le_self D (r+1))
      omega
    · have := skip_step K D hp
      omega

theorem large_cost (L m K r : Nat) :
    units (smooth r) K (2^m) ≤ 2^L*K + (m+1)*units (sources L) K r := by
  induction r with
  | zero =>
    have hh := smooth_bound L K (2^m)
    have h := rows_mono (P:=smooth 0) (Q:=smooth L) K (2^m)
      (fun _ _ _ hs p hp hd => Nat.le_trans (hs p hp hd) (Nat.zero_le _))
    omega
  | succ r ih =>
    by_cases hl : r+1≤L
    · have hh := smooth_bound L K (2^m)
      have h := rows_mono (P:=smooth (r+1)) (Q:=smooth L) K (2^m)
        (fun _ _ _ hs p hp hd => Nat.le_trans (hs p hp hd) hl)
      omega
    by_cases hp : Prime (r+1)
    · have h := step r K (2^m)
      have hu := rows_mono (P:=smooth (r+1)) (Q:=allRows) (K/(r+1)) (2^m)
        (fun _ _ _ _ => True.intro)
      have hm := mono (smooth (r+1)) (K/(r+1)) (Nat.div_le_self (2^m) (r+1))
      have hb := (harmonic_bounds (K/(r+1)) m).1
      have hs : sources L (r+1) := ⟨by omega,hp⟩
      have eq : units (sources L) K (r+1) = units (sources L) K r + K/(r+1) := by rw [units,ite_eq_left hs]
      rw [eq,Nat.mul_add]
      omega
    · have h := skip_step K (2^m) hp
      have hm := Nat.mul_le_mul_left (m+1) (mono (sources L) K (show r≤r+1 by omega))
      omega

end Erdos460.Acquisition.OddCore
