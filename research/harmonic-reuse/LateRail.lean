import AcquisitionFixedPoint
import Ternary

/-!
An actual late owner for the anchored scan. For every B, choose b > B
prime, b = 2 mod 3. For every horizon D ≥ b and endpoint floor K we
can realize owner(3) = b above K. Every later odd power of b through D
is anchor-eligible and has exactly one earlier selected blocker.

The construction spends every prime ≤ D except 3 and b at zero.
Consequently an odd power of b has no possible small blocking prime
except 3. Earlier offsets on that rail are themselves spent at zero.
This is a count obstruction only. The rejected powers have geometric
reciprocal weights and the construction does not control the tail.
-/
set_option warningAsError true
set_option autoImplicit false
namespace Erdos460.LateRail
open Acquisition

def Pure (n D a : Nat) : Prop :=
  ∀ p, Prime p → p ≤ D → p ∣ n-a → p = 3

def Realizes (n D b : Nat) : Prop :=
  D < n ∧ ∀ S, Greedy n S →
    owner n S 3 = b ∧
    ∀ j : Nat, let a := b^(2*j+1)
               a ≤ D → Pure n D a ∧ Nat.Coprime (n-a) n ∧
                 (S a ↔ j = 0) ∧
                 ∀ c, c < a → S c → (¬ Nat.Coprime (n-a) (n-c) ↔ c = b)

private theorem cp {p d : Nat} (hp : Prime p) (h : ¬ p ∣ d) :
    Nat.Coprime p d := by
  rcases hp.2 _ (Nat.gcd_dvd_left p d) with e|e
  · exact e
  · exact False.elim (h (e ▸ Nat.gcd_dvd_right p d : p ∣ d))

private theorem build {b : Nat} (hb : Prime b) (D : Nat) :
    ∃ n, n%3 = 1 ∧ Nat.Coprime b n ∧
      ∀ d, d ≤ D → d%3 ≠ 0 → ¬ b ∣ d → d ∣ n := by
  induction D with
  | zero => exact ⟨1,rfl,by simp,fun d le r => by omega⟩
  | succ D ih =>
    obtain ⟨m,r,c,h⟩ := ih
    by_cases skip : (D+1)%3 = 0 ∨ b ∣ D+1
    · refine ⟨m,r,c,fun d le hd nd => h d ?_ hd nd⟩
      by_cases e : d = D+1
      · subst d
        exact False.elim (skip.elim hd nd)
      omega
    have u := cp hb (fun e => skip (.inr e))
    refine ⟨m*((D+1)*(D+1)),?_,c.mul_right (u.mul_right u),?_⟩
    · have nz : (D+1)%3 ≠ 0 := fun e => skip (.inl e)
      rw [Nat.mul_mod,r,Nat.mul_mod (D+1) (D+1) 3]
      rcases (show (D+1)%3 = 1 ∨ (D+1)%3 = 2 by omega) with e|e <;> rw [e] <;> decide
    · intro d le hd nd
      by_cases e : d = D+1
      · subst d
        exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
      exact Nat.dvd_mul_right_of_dvd (h d (by omega) hd nd) _

private theorem three : Prime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide) hd
  have := Nat.pos_of_dvd_of_pos hd (by decide)
  have ne : d ≠ 2 := by intro e; subst d; revert hd; decide
  omega

private theorem conflict {n a c D : Nat} (an : a < n) (ad : a ≤ D)
    (pure : Pure n D a) (hit : 3 ∣ n-a) (ca : c < a) :
    ¬ Nat.Coprime (n-a) (n-c) ↔ 3 ∣ n-c := by
  constructor
  · intro bad
    by_cases h : 3 ∣ n-c
    · exact h
    apply False.elim
    apply bad
    apply (coprime_iff_no_common_prime (by omega)).mpr
    intro p hp pa pc
    have diff := Nat.dvd_sub pc pa
    rw [show n-c-(n-a) = a-c by omega] at diff
    have le := Nat.le_of_dvd (by omega) diff
    have := pure p hp (by omega) pa
    subst p
    exact h pc
  · exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) hit

private theorem odd_mod {b : Nat} (r : b%3 = 2) (j : Nat) :
    b^(2*j+1)%3 = 2 := by
  induction j with
  | zero => simpa using r
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega, Nat.pow_add, Nat.mul_mod, ih,
      Nat.pow_mod b 2 3, r]

private theorem realize {n D b : Nat} (hb : Prime b) (r : b%3 = 2)
    (bd : b ≤ D) (dn : D < n) (rn : n%3 = 2) (cn : Nat.Coprime b n)
    (wheel : ∀ d, d ≤ D → d%3 ≠ 0 → ¬ b ∣ d → d ∣ n) :
    Realizes n D b := by
  have facts : ∀ j : Nat, let a := b^(2*j+1)
                          a ≤ D → Pure n D a ∧ 3 ∣ n-a := by
    intro j a le
    have ar : a%3 = 2 := odd_mod r j
    refine ⟨?_,by omega⟩
    intro p hp pd pa
    by_cases pt : 3 ∣ p
    · exact ((hp.2 _ pt).resolve_left (by decide)).symm
    have pb : ¬ b ∣ p := by
      intro bp
      have e := (hp.2 _ bp).resolve_left (by have := hb.1; omega)
      subst p
      have ba : b ∣ a := by
        unfold a
        rw [Nat.pow_succ]
        exact Nat.dvd_mul_left _ _
      have bn := (Nat.dvd_sub_iff_left (by omega) ba).mp pa
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hb.1 (Nat.dvd_refl b) bn cn)
    have pn := wheel p pd (by omega) pb
    have ap := (Nat.dvd_sub_iff_right (by omega) pn).mp pa
    have co := (cn.pow_left (2*j+1)).coprime_dvd_left ap
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 (Nat.dvd_refl p) pn co)
  obtain ⟨pure,hit⟩ : Pure n D b ∧ 3 ∣ n-b := by simpa [bd] using facts 0
  refine ⟨dn,?_⟩
  intro S g
  have zero := greedy_zero g (by omega)
  have sb : S b := by
    apply (g b).mpr
    refine ⟨by omega,?_⟩
    intro c lt sc
    by_cases h : Nat.Coprime (n-b) (n-c)
    · exact h
    have hc := (conflict (by omega) bd pure hit lt).mp h
    have small : ¬ b ∣ c := fun e => by have := Nat.le_of_dvd (by omega) e; omega
    have cn' := wheel c (by omega) (by omega) small
    have cc := (Nat.dvd_sub_iff_left (by omega) (Nat.dvd_refl c)).mpr cn'
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < c) cc cn'
      (greedy_pairwise g sc zero (by omega)))
  refine ⟨(owner_spec g three (by omega : b < n)).mpr ⟨sb,hit⟩,?_⟩
  intro j a le
  obtain ⟨pa,ha⟩ := facts j le
  refine ⟨pa,?_,?_,?_⟩
  · by_cases h : Nat.Coprime (n-a) n
    · exact h
    have pos : 0 < a := Nat.pow_pos (by have := hb.1; omega)
    have := (conflict (by omega) le pa ha (by omega : 0 < a)).mp h
    omega
  · constructor
    · intro sa
      have eq := unique_owner g three sa sb ha hit
      by_cases e : j = 0
      · exact e
      have gt : b^1 < a := Nat.pow_lt_pow_right hb.1 (by omega)
      rw [Nat.pow_one] at gt
      omega
    · intro e
      subst j
      simpa [a] using sb
  · intro c lt sc
    rw [conflict (by omega) le pa ha lt]
    exact ⟨fun hc => unique_owner g three sc sb hc hit,fun e => e.symm ▸ hit⟩

/-- The owner is chosen before both the rejection horizon and endpoint floor. -/
theorem late_rail (B : Nat) :
    ∃ b, B < b ∧ Prime b ∧ b%3 = 2 ∧
      ∀ D K, b ≤ D → ∃ n, K < n ∧ Realizes n D b := by
  obtain ⟨b,hb,r,big⟩ := Ternary.fresh (B+3)
  have pr : Prime b := by
    refine ⟨hb.1,fun d hd => ?_⟩
    have := Nat.pos_of_dvd_of_pos hd (by omega)
    have := Nat.le_of_dvd (by omega) hd
    by_cases h : d = 1
    · exact .inl h
    have := hb.2 d (by omega) hd
    omega
  refine ⟨b,by omega,pr,r,?_⟩
  intro D K bd
  obtain ⟨m,mr,mc,w⟩ := build pr D
  let t := b*(K+D+1)
  have tl : K+D+1 ≤ t := by
    simpa [t] using Nat.mul_le_mul_right (K+D+1) (show 1 ≤ b by omega)
  have tc : Nat.Coprime b (3*t+2) := by
    apply cp pr
    intro dv
    have h := Nat.dvd_sub dv (Nat.dvd_mul_left_of_dvd (show b ∣ t from Nat.dvd_mul_right _ _) 3)
    rw [show 3*t+2-3*t = 2 by omega] at h
    have := Nat.le_of_dvd (by decide) h
    omega
  have large : 3*t+2 ≤ m*(3*t+2) := by
    simpa using Nat.mul_le_mul_right (3*t+2) (show 1 ≤ m by omega)
  refine ⟨m*(3*t+2),by omega,realize pr r bd (by omega) ?_ (mc.mul_right tc) ?_⟩
  · rw [Nat.mul_mod,mr,Nat.one_mul]
    omega
  · exact fun d le nz nd => Nat.dvd_mul_right_of_dvd (w d le nz nd) _

/-- The smaller prime cannot exhibit this delay in the anchored convention. -/
theorem owner_two {n : Nat} {S : Nat → Prop} (g : Greedy n S) (hn : 1 < n) :
    owner n S 2 = n%2 := by
  have two : Prime 2 := by
    refine ⟨by decide,fun d hd => ?_⟩
    have := Nat.pos_of_dvd_of_pos hd (by decide)
    have := Nat.le_of_dvd (by decide) hd
    omega
  apply (owner_spec g two (by omega : n%2 < n)).mpr
  refine ⟨(g _).mpr ⟨by omega,?_⟩,by omega⟩
  intro c lt _
  apply (coprime_iff_no_common_prime (by omega)).mpr
  intro p hp pa pc
  have h := Nat.dvd_sub pc pa
  rw [show n-c-(n-n%2) = 1 by omega] at h
  have := Nat.le_of_dvd (by decide) h
  have := hp.1
  omega

/-- No uniform comparison of label and positive owner reciprocal prices,
already for the canonical scan and the fixed label three. -/
theorem unbounded_ratio (C K : Nat) :
    ∃ n, K < n ∧ 3*C < owner n (selected n) 3 := by
  obtain ⟨b,big,_,_,h⟩ := late_rail (3*C)
  obtain ⟨n,kn,_,spec⟩ := h b K (Nat.le_refl b)
  exact ⟨n,kn,by rw [(spec _ (selected_greedy n)).1]; exact big⟩

#print axioms late_rail
#print axioms owner_two
#print axioms unbounded_ratio
end Erdos460.LateRail
