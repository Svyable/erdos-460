module
prelude
public import WeightedCore

/-! Integer bounds for harmonic blocks. -/
@[expose] public section
namespace Erdos460.Acquisition.OddCore

def allRows (_ : Nat) : Prop := True

theorem rows_mono {P Q : Nat → Prop} (K D : Nat)
    (h : ∀ a, 0<a → a≤D → P a → Q a) :
    units P K D ≤ units Q K D := by
  induction D with
  | zero => simp [units]
  | succ D ih =>
    have hi := ih (fun a h1 h2 => h a h1 (by omega))
    simp only [units]
    split
    · rename_i hp
      rw [ite_eq_left (h _ (by omega) (by omega) hp)]
      omega
    · omega

theorem doubled_units (P : Nat → Prop) (K D r : Nat) (hr : 2≤r) :
    2*units P (K/r) D ≤ units P K D := by
  induction D with
  | zero => simp [units]
  | succ D ih =>
    simp only [units]
    split
    · have hdiv : 2*((K/r)/(D+1)) ≤ K/(D+1) := by
        apply (Nat.le_div_iff_mul_le (by omega)).mpr
        rw [Nat.mul_assoc]
        have h1 := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self (K/r) (D+1))
        have h2 := Nat.mul_le_mul_left (K/r) hr
        have h3 := Nat.div_mul_le_self K r
        omega
      omega
    · omega

theorem block_bounds (K x : Nat) (hx : 0<x) (y : Nat) :
    units allRows K x + y*(K/(x+y)) ≤ units allRows K (x+y) ∧
    units allRows K (x+y) ≤ units allRows K x + y*(K/x) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [← Nat.add_assoc]
    simp only [units]
    have ht := Nat.div_le_div_left (show x ≤ x+y+1 by omega) hx (a:=K)
    have ht' := Nat.div_le_div_left (show x+y ≤ x+y+1 by omega) (by omega) (a:=K)
    have hp := Nat.mul_le_mul_left y ht'
    rw [Nat.succ_mul,Nat.succ_mul]
    rw [ite_eq_left (show allRows (x+y+1) from True.intro)]
    omega

theorem harmonic_bounds (K m : Nat) :
    units allRows K (2^m) ≤ (m+1)*K ∧
    (2^m ≤ K → m*K ≤ 4*units allRows K (2^m)) := by
  induction m with
  | zero => simp [units,allRows]
  | succ m ih =>
    have hp := Nat.two_pow_pos m
    have hh := block_bounds K (2^m) hp (2^m)
    rw [Nat.pow_succ, Nat.mul_two]
    constructor
    · have hu := Nat.div_mul_le_self K (2^m)
      rw [Nat.mul_comm] at hu
      rw [Nat.succ_mul (m+1)]
      omega
    · intro hk
      have hi := ih.2 (by omega)
      let x := 2^m
      have hbase := Nat.mod_add_div K (x+x)
      have hm := Nat.mod_lt K (by unfold x; omega : 0<x+x)
      have hq := Nat.div_pos hk (by omega)
      have hg := Nat.mul_le_mul_left (x+x) hq
      rw [Nat.mul_one] at hg
      rw [Nat.add_mul] at hbase hg
      rw [Nat.succ_mul]
      unfold x at *
      omega

end Erdos460.Acquisition.OddCore
