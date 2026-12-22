import research.HeightSieve
open Finset Erdos460.PeriodVariance
namespace Erdos460.HeightSieve

theorem den_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : 0 < den s := by
  refine prod_pos fun p hp => ?_
  have : (1:ℝ) < p := by exact_mod_cast (hs p hp).one_lt
  exact div_pos (by linarith) (by linarith)

theorem den_le {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : den s ≤ 1 := by
  apply prod_le_one₀
  · intro p hp
    have : (1:ℝ) < p := by exact_mod_cast (hs p hp).one_lt
    exact div_nonneg (by linarith) (by linarith)
  · intro p hp
    have : (0:ℝ) < p := by exact_mod_cast (hs p hp).pos
    rw [div_le_iff₀ this]; linarith

theorem price {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    cost s * den s ^ 2 ≤ 1 := by
  unfold cost den
  rw [← prod_pow,← prod_mul_distrib]
  apply prod_le_one₀
  · intros; positivity
  · intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
    have hp' : (0:ℝ)<p := by linarith
    field_simp; nlinarith

theorem floor_den (Y : ℕ) (hy : 0 < Y) : 1 ≤ (Y:ℝ)*V Y := by
  induction Y with
  | zero => omega
  | succ Y ih =>
    have hh : 0 ≤ V Y := V_nonneg _
    by_cases h : (Y+1).Prime
    · have he : Nat.primesLE (Y+1) = insert (Y+1) (Nat.primesLE Y) := by
        ext p
        simp only [Nat.mem_primesLE,mem_insert]
        constructor
        · rintro ⟨hl,hp⟩
          by_cases he : p=Y+1
          · exact Or.inl he
          · exact Or.inr ⟨by omega,hp⟩
        · rintro (rfl|⟨hl,hp⟩)
          · exact ⟨le_rfl,h⟩
          · exact ⟨by omega,hp⟩
      have hn : Y+1 ∉ Nat.primesLE Y := by simp [Nat.mem_primesLE]
      rw [V_eq_prod,he,prod_insert hn,← V_eq_prod]
      push_cast
      have hy0 : 0 < Y := by have := h.two_le; omega
      specialize ih hy0
      convert ih using 1
      field_simp <;> ring
    · have he : Nat.primesLE (Y+1) = Nat.primesLE Y := by
        ext p
        simp only [Nat.mem_primesLE]
        constructor
        · rintro ⟨hl,hp⟩
          have hn : p ≠ Y+1 := by intro e; rw [e] at hp; contradiction
          exact ⟨by omega,hp⟩
        · rintro ⟨hl,hp⟩
          exact ⟨by omega,hp⟩
      rw [V_eq_prod,he,← V_eq_prod,Nat.cast_succ]
      by_cases hy0 : Y = 0
      · subst Y; norm_num [V_eq_prod,Nat.primesLE]
      · specialize ih (by omega); nlinarith

theorem lower {A b H : ℕ} (B : ℕ) {s : Finset ℕ} (hb : 2 ≤ b)
    (hH : 2^(6*b^2) ≤ H) (hs : s ⊆ Nat.primesLE (2^b))
    (ha : ∀ p ∈ s, Nat.Coprime p A) :
    (H:ℝ)*den s/2 ≤ (sift A B H 1 s).card := by
  let X : ℝ := 2^b
  have hx : 4 ≤ X := by
    unfold X
    exact_mod_cast ((show 4 = (2:ℕ)^2 by decide).le.trans (Nat.pow_le_pow_right (by decide) hb))
  have hx0 : 0 < X := by linarith
  have sp := fun p (hp : p ∈ s) => (Nat.mem_primesLE.mp (hs hp)).2
  have hd := den_pos sp
  have hf : 1 ≤ X*den s := by
    have e := floor_den (2^b) (by positivity)
    rw [V_eq_prod,← prod_sdiff hs] at e
    push_cast at e
    have h := den_le (s:=Nat.primesLE (2^b) \ s)
      (fun p hp => (Nat.mem_primesLE.mp (sdiff_subset hp)).2)
    refine e.trans (mul_le_mul_of_nonneg_left ?_ hx0.le)
    exact mul_le_of_le_one_left hd.le h
  have hp : cost s ≤ X^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
    rw [← mul_pow]
    exact (price sp).trans (one_le_pow₀ hf)
  have hr := remainder A B H s 1 (4*b) (by decide) (Nat.coprime_one_left _) (by
    intro p h
    exact ⟨sp p h,ha p h,Nat.coprime_one_left _⟩)
  rw [Nat.cast_one,div_one,show (2:ℝ)^(4*b)=X^4 by unfold X; rw [mul_comm,pow_mul]] at hr
  have hc : (s.card:ℝ)+1 ≤ X := by
    have sub : s ⊆ Ico 2 (2^b+1) := by
      intro p h
      exact mem_Ico.mpr ⟨(sp p h).two_le,Nat.lt_succ_of_le (Nat.mem_primesLE.mp (hs h)).1⟩
    have he := card_le_card sub
    rw [Nat.card_Ico] at he
    have hpos : 0 < (2:ℕ)^b := by positivity
    unfold X
    exact_mod_cast (show s.card+1 ≤ 2^b by omega)
  have hbig : X^(4*b)*X^2 ≤ H := by
    unfold X
    rw [← pow_add,← pow_mul]
    exact_mod_cast ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show b*(4*b+2) ≤ 6*b^2 by nlinarith)).trans hH)
  have hsmall : 4 ≤ X^2*den s := by nlinarith [mul_le_mul_of_nonneg_left hf hx0.le]
  have hpos : (0:ℝ) ≤ H := by positivity
  have h1 : (H:ℝ)*cost s/X^4 ≤ H*den s/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    calc
      _ ≤ (H:ℝ)*X^2*4 := by gcongr
      _ ≤ H*X^2*(X^2*den s) := by gcongr
      _ = _ := by ring
  have h2 : ((s.card:ℝ)+1)^(4*b) ≤ H*den s/4 := by
    apply (pow_le_pow_left₀ (by positivity) hc (4*b)).trans
    rw [le_div_iff₀ (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ X^(4*b))).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbig hd.le)
  linarith [(abs_le.mp hr).1]

end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.lower
