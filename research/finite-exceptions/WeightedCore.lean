module
prelude
public import ActualScan
public import Init.Data.Nat.Div.Lemmas

/-! Finite reciprocal inequalities for every integer scale. Choosing a common
multiple of the denominators makes all divisions exact. -/
@[expose] public section

namespace Erdos460.Acquisition.OddCore

open Classical in
noncomputable def units (P : Nat → Prop) (K : Nat) : Nat → Nat
  | 0 => 0
  | a+1 => units P K a + if P (a+1) then K/(a+1) else 0

def roughAfter (n c a : Nat) : Prop :=
  c<a ∧ selected n a ∧ ¬ProperAt n a

def properChosen (n a : Nat) : Prop := selected n a ∧ ProperAt n a

def sources (c p : Nat) : Prop := c<p ∧ Prime p

variable {n c B : Nat}

theorem mono (P : Nat → Prop) (K : Nat) {x y : Nat} (h : x≤y) :
    units P K x ≤ units P K y := by
  induction y with
  | zero =>
    have : x=0 := by omega
    subst x
    exact Nat.le_refl _
  | succ y ih =>
    by_cases e : x=y+1
    · subst x; exact Nat.le_refl _
    have := ih (by omega)
    rw [units]
    omega

private theorem half_power {i j : Nat} (h : 2^i < 2^j) :
    2^i * 2 ≤ 2^j := by
  induction j generalizing i with
  | zero =>
    have := Nat.two_pow_pos i
    rw [Nat.pow_zero] at h
    omega
  | succ j ih =>
    rw [Nat.pow_succ] at h ⊢
    cases i with
    | zero =>
      have := Nat.two_pow_pos j
      rw [Nat.pow_zero]
      omega
    | succ i =>
      rw [Nat.pow_succ] at h ⊢
      have := ih (i:=i) (by omega)
      omega

private theorem charge (K x : Nat) (hx : 0<x) :
    K/(x*2) + K/(x*2) ≤ K/x := by
  apply (Nat.le_div_iff_mul_le hx).mpr
  rw [Nat.add_mul, ← Nat.mul_two, Nat.mul_assoc]
  exact Nat.div_mul_le_self _ _

theorem rough_reserve (h : Profile c B n) (K d : Nat) (hd : d≤B) :
    ∀ u : Nat, 0<u → (∀ a, a≤d → roughAfter n c a → a-c≤u) →
      units (roughAfter n c) K d + K/u ≤ K := by
  induction d with
  | zero =>
    intro u _ _
    rw [units, Nat.zero_add]
    exact Nat.div_le_self _ _
  | succ d ih =>
    intro u hu htop
    rw [units]
    split
    · rename_i hm
      have hc := hm.1
      obtain ⟨k,hk,he⟩ := (selected_rough_iff h (selected_greedy n) hc hd).mp hm.2
      cases k with
      | zero => omega
      | succ k =>
        rw [Nat.pow_succ] at he
        have hk0 := Nat.two_pow_pos k
        have prev := ih (by omega) (2^k) hk0 (by
          intro a ha hr
          obtain ⟨j,_,hj⟩ := (selected_rough_iff h (selected_greedy n) hr.1 (by omega)).mp hr.2
          have hp := half_power (i:=j) (j:=k+1) (by rw [Nat.pow_succ]; omega)
          rw [Nat.pow_succ] at hp
          omega)
        have ht := htop _ (Nat.le_refl _) hm
        have h₁ := Nat.div_le_div_left (by omega : 2^k*2≤d+1) (by omega) (a:=K)
        have h₂ := Nat.div_le_div_left (by omega : 2^k*2≤u) (by omega) (a:=K)
        have := charge K (2^k) hk0
        omega
    · have := ih (by omega) u hu (fun a ha => htop a (by omega))
      omega

theorem rough_bound (h : Profile c B n) (K : Nat) :
    units (roughAfter n c) K B ≤ K := by
  have := rough_reserve h K B (Nat.le_refl _) (B+1) (by omega) (fun a ha _ => by omega)
  exact Nat.le_trans (Nat.le_add_right _ _) this

theorem prime_lower (h : Profile c B n) (K D : Nat) (hd : c+2*D≤B) :
    units (sources c) K D ≤ units (properChosen n) (3*K) (c+2*D) := by
  induction D with
  | zero => rw [units]; exact Nat.zero_le _
  | succ D ih =>
    have hi := ih (by omega)
    have hle := mono (properChosen n) (3*K) (x:=c+2*D) (y:=c+2*D+1) (by omega)
    rw [units,show c+2*(D+1)=c+2*D+1+1 by omega,units]
    split
    · rename_i hs
      have hc := hs.1
      have chosen : properChosen n (c+2*D+1+1) :=
        (selected_proper_iff h (selected_greedy n) (by omega) (by omega)).mpr
          ⟨D+1,hs.2,hc,by omega⟩
      rw [ite_eq_left chosen]
      have hdiv : K/(D+1) ≤ 3*K/(c+2*D+1+1) := by
        apply (Nat.le_div_iff_mul_le (by omega)).mpr
        have h₁ := Nat.mul_le_mul_left (K/(D+1)) (show c+2*D+1+1 ≤ (D+1)*3 by omega)
        rw [← Nat.mul_assoc] at h₁
        have h₂ := Nat.div_mul_le_self K (D+1)
        omega
      omega
    · omega

theorem weighted (h : Profile c B n) (K D : Nat) (hd : c+2*D≤B) :
    units (roughAfter n c) K B ≤ K ∧
    units (sources c) K D ≤ units (properChosen n) (3*K) B :=
  ⟨rough_bound h K, Nat.le_trans (prime_lower h K D hd) (mono _ _ hd)⟩

#print axioms rough_bound
#print axioms prime_lower
#print axioms weighted
end Erdos460.Acquisition.OddCore
