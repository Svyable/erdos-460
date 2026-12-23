import ShiftTailWeight
import Simultaneous
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Factorial

namespace Erdos460.Acquisition.ShiftTail
open Finset

private theorem lift_profile (f : ℕ → ℕ) (D K : ℕ) :
    ∃ n > K, ∀ q, Nat.Prime q → q ≤ D → n ≡ f q [MOD q] := by
  let s := D.primesLE
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ h => (Nat.mem_primesLE.mp h).2
  obtain ⟨m,hm⟩ := Nat.chineseRemainderOfFinset f id s
    (fun i hi => (hs i hi).ne_zero) (fun {p} hp {q} hq hne =>
      (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne)
  let M := ∏ p ∈ s, p
  have hM : 0 < M := prod_pos fun i hi => (hs i hi).pos
  refine ⟨m + (K+1)*M, ?_, ?_⟩
  · have := Nat.le_mul_of_pos_right (K+1) hM
    omega
  intro p hp hl
  have hi : p ∈ s := Nat.mem_primesLE.mpr ⟨hl,hp⟩
  have dp : p ∣ M := dvd_prod_of_mem id hi
  have h1 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dp (K+1))
  simpa using (hm p hi).add h1

private def Planted (n b r : ℕ) (C : ℝ) : Prop :=
  ∃ X D : ℕ, b < D ∧ D < n ∧ D^2 < n ∧ b + b.factorial*X ≤ D ∧
    C < primeTail (b + (b+b.factorial)^r) X / ((b:ℝ) + b.factorial) ∧
    ∀ q, Nat.Prime q → q ≤ D → (q ∣ n-b ↔ b < q)

/-- Extend any prescribed prefix. The new owner is the old unit offset. -/
private theorem plant (K j r : ℕ) (C : ℝ) (f : ℕ → ℕ) :
    ∃ n > K+1, (∀ q, Nat.Prime q → q ≤ K → n ≡ f q [MOD q]) ∧
      ∃ B : Finset ℕ, B.card = j ∧ ∀ b ∈ B, K < b ∧ Planted n b r C := by
  induction j with
  | zero =>
    obtain ⟨n,hn,h⟩ := lift_profile f K (K+1)
    exact ⟨n,hn,h,∅,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨m,hm,hf,B,hcard,hB⟩ := ih
    let b := m-1
    have hb : K < b := by unfold b; omega
    have hb0 : 0 < b := by omega
    obtain ⟨X,hX⟩ := primeTail_diverges (b + (b+b.factorial)^r) (C*((b:ℝ)+b.factorial)+1)
    let D := b + b.factorial*X + 1
    have hD : b < D := by unfold D; omega
    obtain ⟨n,hn,h⟩ := lift_profile (fun q => if q ≤ b then m else b) D (D^2+D+m)
    have old : ∀ q, Nat.Prime q → q ≤ b → n ≡ m [MOD q] := by
      intro q hq hl
      simpa only [ite_eq_left hl] using h q hq (by omega)
    have prev : ∀ a ∈ B, a < b := by
      intro a ha
      obtain ⟨_,_,_,hu,hv,_⟩ := hB a ha
      unfold b
      omega
    refine ⟨n,by omega,fun q hq hl => (old q hq (by omega)).trans (hf q hq hl),
      insert b B,by rw [card_insert_of_notMem (fun e => (Nat.lt_irrefl b) (prev b e)),hcard],?_⟩
    intro a ha
    rcases mem_insert.mp ha with e|e
    · subst a
      refine ⟨hb,X,D,hD,by omega,by omega,by unfold D; omega,?_,?_⟩
      · apply (lt_div_iff₀ (by positivity : 0 < (b:ℝ)+b.factorial)).mpr
        linarith [hX X le_rfl]
      intro q hq hl
      rw [← Nat.modEq_iff_dvd' (by omega : b ≤ n)]
      by_cases he : q ≤ b
      · have bad : ¬ b ≡ n [MOD q] := by
          intro eq
          have hd := (Nat.modEq_iff_dvd' (by unfold b; omega : b ≤ m)).mp
            (eq.trans (old q hq he))
          rw [show m-b=1 by unfold b; omega] at hd
          exact hq.not_dvd_one hd
        exact iff_of_false bad (not_lt.mpr he)
      · have eq : n ≡ b [MOD q] := by simpa only [ite_eq_right he] using h q hq hl
        exact iff_of_true eq.symm (by omega)
    · obtain ⟨haK,Z,L,haL,hLm,hL2,hZ,hC,hh⟩ := hB a e
      refine ⟨haK,Z,L,haL,by omega,by omega,hZ,hC,?_⟩
      intro q hq hl
      have eq := old q hq (by unfold b; omega)
      rw [← hh q hq hl,← Nat.modEq_iff_dvd' (by omega : a ≤ n),
        ← Nat.modEq_iff_dvd' (by omega : a ≤ m)]
      exact ⟨fun h' => h'.trans eq,fun h' => h'.trans eq.symm⟩

/-- Each prescribed owner is selected and is the unique earlier selected
blocker of a whole batch. All the labels are above the owner. -/
def Heavy (n b r : ℕ) (S : ℕ → Prop) (C : ℝ) : Prop :=
  S b ∧ ∃ A : Finset ℕ, C < mass A ∧
    ∀ a ∈ A, b < a ∧ a < n ∧ a^2 < n ∧ ¬ S a ∧
      (∃ p, b < p ∧ a^r < p^(r+1) ∧ (∀ q, Label n a q ↔ q = p) ∧ p ∣ n-b) ∧
      ∀ c, S c → Witness n a c → c = b

private theorem harvest {n b r : ℕ} {C : ℝ} {S : ℕ → Prop}
    (hb : 0 < b) (h : Planted n b r C) (g : Greedy n S) : Heavy n b r S C := by
  obtain ⟨X,D,hbD,hD,hD2,hu,hC,hf⟩ := h
  have sel : S b := by
    refine (g b).mpr ⟨by omega,?_⟩
    intro a ha _
    by_contra hx
    obtain ⟨q,hq,hqb,hqa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hx
    have hg := Nat.dvd_sub hqa hqb
    rw [show n-a-(n-b)=b-a by omega] at hg
    have := Nat.le_of_dvd (by omega : 0 < b-a) hg
    have := (hf q hq (by omega)).mp hqb
    omega
  let P := (Icc ((b + (b+b.factorial)^r)+1) X).filter Nat.Prime
  let t := fun p => b + b.factorial*p
  have fac := Nat.factorial_pos b
  have inj : Function.Injective t :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left fac (Nat.add_left_cancel e)
  refine ⟨sel,P.image t,hC.trans_le ?_,?_⟩
  · unfold mass primeTail
    rw [sum_image inj.injOn,sum_div]
    apply sum_le_sum
    intro p hp
    have hp0 := (mem_filter.mp hp).2.pos
    have ht : 0 < t p := by unfold t; positivity
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have l : t p ≤ p*(b+b.factorial) := by
      unfold t
      rw [Nat.mul_add,Nat.mul_comm p b.factorial]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left b hp0) _
    exact_mod_cast l
  intro a ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  obtain ⟨hcut,hpx⟩ := mem_Icc.mp hi
  have hbp : b < p := by omega
  have scale : (t p)^r < p^(r+1) := by
    have l : t p ≤ p*(b+b.factorial) := by
      unfold t
      rw [Nat.mul_add,Nat.mul_comm p b.factorial]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left b hp.pos) _
    apply (Nat.pow_le_pow_left l r).trans_lt
    rw [mul_pow,pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hp.pos _)
  have tl : b < t p := Nat.lt_add_of_pos_right (Nat.mul_pos fac hp.pos)
  have tu : t p ≤ D := by have := Nat.mul_le_mul_left b.factorial hpx; unfold t; omega
  have pt : p ≤ t p := (Nat.le_mul_of_pos_left p fac).trans (Nat.le_add_left _ _)
  have hd := (hf p hp (by omega)).mpr hbp
  have only : ∀ q, Label n (t p) q ↔ q = p := by
    intro q
    have he : n-t p = n-b-b.factorial*p := by unfold t; rw [Nat.sub_sub]
    have hg : b.factorial*p ≤ n-b := by unfold t at tu; omega
    constructor
    · rintro ⟨hq,hl,hdiv⟩
      rw [he] at hdiv
      by_cases l : q ≤ b
      · have hv := dvd_mul_of_dvd_left (Nat.dvd_factorial hq.pos l) p
        have := (hf q hq (by omega)).mp ((Nat.dvd_sub_iff_left hg hv).mp hdiv)
        omega
      have hv := (Nat.dvd_sub_iff_right hg ((hf q hq (by omega)).mpr (by omega))).mp hdiv
      rw [hq.dvd_mul,hq.dvd_factorial,Nat.prime_dvd_prime_iff_eq hq hp] at hv
      omega
    · rintro rfl
      refine ⟨hp,pt,?_⟩
      rw [he]
      exact Nat.dvd_sub hd (dvd_mul_left _ _)
  have ht := (only p).mpr rfl
  refine ⟨tl,by omega,(Nat.pow_le_pow_left tu 2).trans_lt hD2,?_,⟨p,hbp,scale,only,hd⟩,?_⟩
  · intro bad
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt ht.2.2 hd
      (greedy_pairwise g bad sel tl.ne')
  · rintro c sc ⟨_,q,l,dc⟩
    rw [(only q).mp l] at dc
    exact unique_owner g ((prime_iff_natPrime _).mpr hp) sc sel dc hd

/-- Any finite residue prescription admits arbitrarily many distinct
heavy owners, all past K, simultaneously below the square root. -/
theorem many_heavy_owners (K j r : ℕ) (C : ℝ) (f : ℕ → ℕ) :
    ∃ n > K+1, (∀ q, Nat.Prime q → q ≤ K → n ≡ f q [MOD q]) ∧
      ∃ B : Finset ℕ, B.card = j ∧ mass B ≤ (j:ℝ)/(K+1) ∧
        ∀ b ∈ B, K < b ∧ ∀ S, Greedy n S → Heavy n b r S C := by
  obtain ⟨n,hn,hf,B,hcard,hB⟩ := plant K j r C f
  refine ⟨n,hn,hf,B,hcard,?_,?_⟩
  · calc
      _ ≤ ∑ _b ∈ B, (1:ℝ)/(K+1) := by
        apply sum_le_sum
        intro b hb
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (show K+1 ≤ b from (hB b hb).1)
      _ = _ := by rw [sum_const,nsmul_eq_mul,hcard,mul_one_div]
  intro b hb
  obtain ⟨hl,hp⟩ := hB b hb
  exact ⟨hl,fun _ g => harvest (by omega) hp g⟩

#print axioms many_heavy_owners
end Erdos460.Acquisition.ShiftTail
