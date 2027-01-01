module
prelude
public import PrimeDivergence

/-! A centre outside the greedy set with a bounded number of exceptional
primes. The primes may vary with the endpoint and the cutoff. -/
@[expose] public section
namespace Erdos460.Acquisition.OddCore

variable {c n B R p q m : Nat}

/-- At most s primes in (R,B] fail to divide x. Equivalently there is no
increasing list of s+1 such primes. -/
def few (x B R : Nat) : Nat → Prop
  | 0 => ∀ q, Prime q → R<q → q≤B → q ∣ x
  | s+1 => ∀ q, Prime q → R<q → q≤B → ¬q ∣ x → few x B q s

theorem few_mono {x L s : Nat} (h : few x B R s) (hl : R≤L) : few x B L s := by
  cases s with
  | zero => exact fun q hp hq => h q hp (by omega)
  | succ s => exact fun q hp hq => h q hp (by omega)

private theorem prime_mul {x y : Nat} (hq : Prime q) (hd : q ∣ x*y) :
    q ∣ x ∨ q ∣ y := by
  by_cases ht : q ∣ x
  · exact Or.inl ht
  have hi : Nat.Coprime q x := by
    apply (coprime_iff_no_common_prime (by have := hq.1; omega)).mpr
    intro p hp hd hpx
    have e := (hq.2 p hd).resolve_left (by have := hp.1; omega)
    exact ht (e ▸ hpx)
  exact Or.inr (hi.dvd_of_dvd_mul_left hd)

def cap : Nat → Nat
  | 0 => 1
  | r+1 => (r+1)*cap r

/-- A multiplier that kills precisely the exceptional primes through R. -/
theorem multiplier (x R : Nat) : ∃ m, 0<m ∧ m≤cap R ∧
    (∀ q, Prime q → q≤R → ¬q ∣ x → q ∣ m) ∧
    ∀ q, Prime q → q ∣ m → ¬ q ∣ x := by
  induction R with
  | zero =>
    refine ⟨1,by decide,Nat.le_refl _,fun q hq hle => ?_,fun q hq hd => ?_⟩
    · have := hq.1; omega
    · have := Nat.le_of_dvd (by decide : 0<1) hd; have := hq.1; omega
  | succ r ih =>
    obtain ⟨m,hm,hmr,ha,hb⟩ := ih
    rw [cap]
    by_cases he : Prime (r+1) ∧ ¬(r+1) ∣ x
    · refine ⟨(r+1)*m,Nat.mul_pos (by omega) hm,Nat.mul_le_mul_left _ hmr,
        fun q hq hle hn => ?_,fun q hq hd => ?_⟩
      · by_cases e : q=r+1
        · subst q; exact Nat.dvd_mul_right _ _
        · exact Nat.dvd_trans (ha q hq (by omega) hn) (Nat.dvd_mul_left _ _)
      · rcases prime_mul hq hd with h|h
        · have e := (he.1.2 q h).resolve_left (by have := hq.1; omega)
          subst q; exact he.2
        · exact hb q hq h
    · have ht := Nat.mul_le_mul_right (cap r) (show 1≤r+1 by omega)
      rw [Nat.one_mul] at ht
      refine ⟨m,hm,by omega,fun q hq hle hn => ?_,hb⟩
      by_cases e : q=r+1
      · subst q; exact False.elim (he ⟨hq,hn⟩)
      · exact ha q hq (by omega) hn

/-- If c is rejected, the prime p has a selected owner c+jp with
1 ≤ j ≤ m. Its translate is divisible by p, so the owner is proper. -/
theorem forced_owner (hn : B<n) (hc : ¬selected n c) (hp : Prime p)
    (hpR : R<p) (hpc : c<p) (hm : 0<m) (hb : c+m*p≤B)
    (h : few (n-c) B R 0)
    (ha : ∀ q, Prime q → q≤R → ¬q ∣ n-c → q ∣ m)
    (hd : ∀ q, Prime q → q ∣ m → ¬q ∣ n-c) :
    ∃ j, 0<j ∧ j≤m ∧ properChosen n (c+j*p) := by
  have hpositive := hp.1
  have hmp := Nat.mul_le_mul_right p hm
  rw [Nat.one_mul] at hmp
  have hpcand := Nat.dvd_sub (h p hp hpR (by omega)) (Nat.dvd_mul_left p m)
  rw [show n-c-m*p = n-(c+m*p) by omega] at hpcand
  have own : ∃ b, b≤c+m*p ∧ selected n b ∧ p ∣ n-b := by
    by_cases hs : selected n (c+m*p)
    · exact ⟨_,Nat.le_refl _,hs,hpcand⟩
    apply Classical.byContradiction
    intro hnone
    apply hs
    apply (selected_greedy n _).mpr
    refine ⟨by omega,?_⟩
    intro b hbl hbs
    apply (coprime_iff_no_common_prime (by omega)).mpr
    intro q hq hqd hqb
    have hg := Nat.dvd_sub hqb hqd
    rw [show n-b-(n-(c+m*p))=c+m*p-b by omega] at hg
    have hle := Nat.le_of_dvd (by omega : 0<c+m*p-b) hg
    have hx : q ∣ n-c := by
      by_cases hqr : R<q
      · exact h q hq hqr (by omega)
      apply Classical.byContradiction
      intro hneq
      have hh := Nat.dvd_add hqd (Nat.dvd_trans (ha q hq (by omega) hneq)
        (Nat.dvd_mul_right _ p))
      rw [show n-(c+m*p)+m*p=n-c by omega] at hh
      exact hneq hh
    have ht := Nat.dvd_sub hx hqd
    rw [show n-c-(n-(c+m*p))=m*p by omega] at ht
    have hqp := (prime_mul hq ht).resolve_left (fun hqm => hd q hq hqm hx)
    have e := (hp.2 q hqp).resolve_left (by have := hq.1; omega)
    subst q
    exact hnone ⟨b,by omega,hbs,hqb⟩
  obtain ⟨b,hbl,hbs,hbd⟩ := own
  have hpb := h p hp hpR (by omega)
  have hcb : c<b := by
    by_cases he : c=b
    · subst b; contradiction
    by_cases hh : c<b
    · exact hh
    have ht := Nat.dvd_sub hbd hpb
    rw [show n-b-(n-c)=c-b by omega] at ht
    have := Nat.le_of_dvd (by omega : 0<c-b) ht
    omega
  have ht := Nat.dvd_sub hpb hbd
  rw [show n-c-(n-b)=b-c by omega] at ht
  obtain ⟨j,hj⟩ := ht
  rw [Nat.mul_comm] at hj
  have hj0 : 0<j := by
    by_cases hz : j=0
    · subst j; rw [Nat.zero_mul] at hj; omega
    · omega
  have hjm : j≤m := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<p)
    rw [Nat.mul_comm p j, Nat.mul_comm p m]
    omega
  have hbj := Nat.mul_le_mul_right p hj0
  rw [Nat.one_mul] at hbj
  refine ⟨j,hj0,hjm,?_⟩
  rw [show c+j*p=b by omega]
  exact ⟨hbs,p,hp,by omega,hbd⟩

#print axioms forced_owner
end Erdos460.Acquisition.OddCore
