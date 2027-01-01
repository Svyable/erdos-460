module
prelude
public import OddProof

@[expose] public section
namespace Erdos460.Acquisition.OddCore
variable {q a n B c : Nat} {S : Nat → Prop}

theorem support (d : Nat) (hd : 0<d) :
    (∃ k : Nat, d=2^k) ∨ ∃ p : Nat, Prime p ∧ p≠2 ∧ p ∣ d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hone : d=1
    · exact Or.inl ⟨0,hone⟩
    by_cases he : 2 ∣ d
    · obtain ⟨x,hx⟩ := he
      rcases ih x (by omega) (by omega) with ⟨k,hk⟩ | ⟨p,hp,hne,hpd⟩
      · exact Or.inl ⟨k+1,by rw [hx,hk,Nat.pow_succ,Nat.mul_comm]⟩
      · exact Or.inr ⟨p,hp,hne,Nat.dvd_trans hpd ⟨2,by omega⟩⟩
    · obtain ⟨p,hp,hpd⟩ := prime_factor (show 1<d by omega)
      exact Or.inr ⟨p,hp,fun eq => he (eq ▸ hpd),hpd⟩

theorem power_free (hq : Prime q) (hne : q≠2) (k : Nat) : ¬ q ∣ 2^k := by
  intro hd
  induction k with
  | zero =>
    have := Nat.le_of_dvd (show 0<2^0 by decide) hd
    have := hq.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at hd
    obtain ⟨t,ht⟩ := halve hq hne hd (Nat.dvd_mul_right _ _)
    rw [Nat.mul_assoc] at ht
    exact ih ⟨t,by omega⟩

theorem two_prime : Prime 2 := by
  refine ⟨by decide,fun d h => ?_⟩
  have := Nat.le_of_dvd (by decide : 0<2) h
  have : d≠0 := by intro he; subst d; simp at h
  omega

theorem rough_selected (g : Greedy n S) (ha : a<n) (hr : ¬ProperAt n a) : S a := by
  apply (g a).mpr
  refine ⟨ha,fun b hb _ => (coprime_iff_no_common_prime (by omega)).mpr ?_⟩
  intro p hp hd hpb
  have ht := Nat.dvd_sub hpb hd
  rw [show n-b-(n-a)=a-b by omega] at ht
  have := Nat.le_of_dvd (by omega : 0<a-b) ht
  exact hr ⟨p,hp,by omega,hd⟩

theorem selected_rough_iff (h : Profile c B n) (g : Greedy n S) (hc : c<a) (ha : a≤B) :
    S a ∧ ¬ ProperAt n a ↔ ∃ k : Nat, 0<k ∧ a=c+2^k := by
  have hn := h.lt
  have he := h.even
  have ho := h.odd
  have ht := h.gt
  constructor
  · rintro ⟨hs,hr⟩
    have h2 := even_rejected h g hs (by omega)
    rcases support (a-c) (by omega) with ⟨k,hk⟩ | ⟨p,hp,hne,hd⟩
    · have hpos : 0<k := by
        by_cases e : k=0
        · subst k
          rw [Nat.pow_zero] at hk
          omega
        · omega
      exact ⟨k,hpos,by omega⟩
    · have hle := Nat.le_of_dvd (by omega : 0<a-c) hd
      have hpd := Nat.dvd_sub (h.dvd p hp hne (by omega)) hd
      rw [show n-c-(a-c)=n-a by omega] at hpd
      exact False.elim (hr ⟨p,hp,by omega,hpd⟩)
  · rintro ⟨k,hk,heq⟩
    have hr : ¬ ProperAt n a := by
      rintro ⟨p,hp,hpa,hpd⟩
      have h2 : 2 ∣ 2^k := by
        cases k with
        | zero => omega
        | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
      have hne : p ≠ 2 := by intro e; subst p; omega
      have hd := Nat.dvd_sub (h.dvd p hp hne (by omega)) hpd
      rw [show n-c-(n-a)=2^k by omega] at hd
      exact power_free hp hne k hd
    exact ⟨rough_selected g (by omega) hr,hr⟩

theorem classification (h : Profile c B n) (g : Greedy n S) (hc : 3*c<a) (ha : a≤B) :
    S a ↔ (∃ k : Nat, 0<k ∧ a=c+2^k) ∨ (∃ p : Nat, Prime p ∧ c<p ∧ a=c+2*p) := by
  rw [← selected_rough_iff h g (by omega) ha, ← selected_proper_iff h g hc ha]
  constructor
  · intro hs
    by_cases hp : ProperAt n a
    · exact Or.inr ⟨hs,hp⟩
    · exact Or.inl ⟨hs,hp⟩
  · rintro (⟨hs,_⟩|⟨hs,_⟩) <;> exact hs

#print axioms selected_rough_iff
#print axioms classification
end Erdos460.Acquisition.OddCore
