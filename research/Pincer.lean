import research.MirrorWindow

namespace Erdos460.HeightSieve
open DeepBlocks DensityOne PeriodVariance

/-- One scale finds a left interval. The next finds a right interval inside
its reflection. The midpoint n is fixed before either search. -/
theorem pincer {n A B L : ℕ} {C : ℝ} (hl : L = Nat.log 2 n) (ha : L ≤ A)
    (hb : 4*A ≤ B) (hn : 4*B ≤ n)
    (left : ∀ X ≥ B, ∃ i < B, C < past (X+i) (8*A))
    (right : ∀ X ≥ A, ∃ i < A, C < past (X+i) (4*L)) :
    ∃ h, B ≤ h ∧ h ≤ 3*B ∧ Window C (n-h) L ∧ Window C (n+h) L := by
  obtain ⟨i,hi,hi'⟩ := left (n-2*B) (by omega)
  let t := n-2*B+i
  let X := 2*n-t+2*L
  have ht : t+B ≤ n ∧ n ≤ t+2*B := by unfold t; omega
  obtain ⟨j,hj,hj'⟩ := right X (by unfold X; omega)
  let u := X+j
  have hu : u+t=2*n+2*L+j := by unfold u X; omega
  have hlog (x : ℕ) (hx : x ≤ 2*n) : Nat.log 8 x ≤ L := by
    have hp : n < 2^(L+1) := by rw [hl]; exact Nat.lt_pow_succ_log_self (by decide) n
    by_cases h : x = 0
    · simp [h]
    apply Nat.le_of_lt_succ
    apply Nat.log_lt_of_lt_pow h
    rw [show (8:ℕ)=4*2 by decide,mul_pow]
    have he : 2 ≤ (4:ℕ)^(L+1) := (show 2 ≤ (4:ℕ)^1 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ he)
  let h := u-L-n
  have hh : h+n+L=u := by unfold h; omega
  refine ⟨h,by omega,by omega,?_,?_⟩
  · apply wide_donor (t:=t) (D:=4*A) ((hlog t (by omega)).trans (by omega))
      (by omega) (by omega) (by omega)
    rw [show 2*(4*A)=8*A by omega]
    exact hi'
  · apply wide_donor (t:=u) (D:=2*L) ((hlog u (by omega)).trans (by omega))
      (by omega) (by omega) (by omega)
    rw [show 2*(2*L)=4*L by omega]
    exact hj'

theorem narrow_pincer {n A B L : ℕ} {C : ℝ} (hl : L = Nat.log 2 n) (ha : L ≤ A)
    (hb : 4*A ≤ B) (hn : 4*B ≤ n)
    (left : ∀ X ≥ B, ∃ i < B, C < stripMass (X+i) (8*A) B.sqrt)
    (right : ∀ X ≥ A, ∃ i < A, C < stripMass (X+i) (4*L) A.sqrt) :
    ∃ h, B ≤ h ∧ h ≤ 3*B ∧ LocalWindow C (n-h) L B.sqrt ∧ LocalWindow C (n+h) L B.sqrt := by
  obtain ⟨i,hi,hi'⟩ := left (n-2*B) (by omega)
  let t := n-2*B+i
  let X := 2*n-t+2*L
  have ht : t+B ≤ n ∧ n ≤ t+2*B := by unfold t; omega
  obtain ⟨j,hj,hj'⟩ := right X (by unfold X; omega)
  let u := X+j
  have hu : u+t=2*n+2*L+j := by unfold u X; omega
  have hlog (x : ℕ) (hx : x ≤ 2*n) : Nat.log 8 x ≤ L := by
    have hp : n < 2^(L+1) := by rw [hl]; exact Nat.lt_pow_succ_log_self (by decide) n
    by_cases h : x = 0
    · simp [h]
    apply Nat.le_of_lt_succ
    apply Nat.log_lt_of_lt_pow h
    rw [show (8:ℕ)=4*2 by decide,mul_pow]
    have he : 2 ≤ (4:ℕ)^(L+1) := (show 2 ≤ (4:ℕ)^1 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ he)
  let h := u-L-n
  have hh : h+n+L=u := by unfold h; omega
  refine ⟨h,by omega,by omega,?_,?_⟩
  · apply local_donor (t:=t) (D:=4*A) ((hlog t (by omega)).trans (by omega))
      (by omega) (by omega) (by omega)
    rw [show 2*(4*A)=8*A by omega]
    exact hi'
  · apply local_donor (t:=u) (D:=2*L) ((hlog u (by omega)).trans (by omega))
      (by omega) (by omega) (by omega)
    rw [show 2*(2*L)=4*L by omega]
    refine hj'.trans_le ?_
    unfold stripMass weight
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro m hm
    obtain ⟨hm',he,hs⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hm',he,hs.trans (Nat.le_sqrt.mpr ((Nat.sqrt_le A).trans (by omega : A ≤ B)))⟩

def exponent (M v : ℕ) := 6*(2^M*(v+6))^2
def radiusBound (M n : ℕ) :=
  2^exponent M (exponent M (Nat.log 2 (Nat.log 2 n)))

private theorem room {v : ℕ} (hv : 64 ≤ v) : v^8 ≤ 2^v := by
  induction v, hv using Nat.le_induction with
  | base => norm_num
  | succ v hv ih =>
    have h : (v+1)*32 ≤ 33*v := by omega
    have ht := Nat.pow_le_pow_left h 8
    rw [mul_pow,mul_pow] at ht
    rw [pow_succ 2 v]
    apply le_of_mul_le_mul_right _ (by decide : 0 < (32:ℕ)^8)
    calc
      _ ≤ 33^8 * v^8 := ht
      _ ≤ (2*32^8) * 2^v := Nat.mul_le_mul (by decide) ih
      _ = _ := by ring

private theorem fit {M v : ℕ} (hv : 64+24*(2^M)^2 ≤ v) :
    exponent M (exponent M v)+v ≤ 2^v := by
  have step (x : ℕ) (hx : 6 ≤ x) : exponent M x ≤ v*x^2 := by
    calc
      _ ≤ 6*(2^M*(2*x))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (by omega)) 2)
      _ = (24*(2^M)^2)*x^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hlo : 6 ≤ exponent M v := by unfold exponent; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h1 := step v (by omega)
  have h2 := (step (exponent M v) hlo).trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_left h1 2))
  have hh : v ≤ v^7 := (show v ≤ v^1 by rw [pow_one]).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  calc
    _ ≤ v*(v*v^2)^2+v^7 := Nat.add_le_add h2 hh
    _ = 2*v^7 := by ring
    _ ≤ v*v^7 := Nat.mul_le_mul_right _ (by omega)
    _ = v^8 := by ring
    _ ≤ _ := room (by omega)

theorem all_bands (hm : MertensLower) (C : ℝ) :
    ∃ M K : ℕ, ∀ n ≥ K, let B := radiusBound M n; let L := Nat.log 2 n;
      4*B ≤ n ∧ ∀ D ≥ B, 4*D ≤ n →
        ∃ h, D ≤ h ∧ h ≤ 3*D ∧ LocalWindow C (n-h) L D.sqrt ∧ LocalWindow C (n+h) L D.sqrt := by
  obtain ⟨c,hc,hM⟩ := hm
  let r := c/Real.log 2
  have hr : 0 < r := div_pos hc (Real.log_pos (by norm_num))
  have hv (b : ℕ) (hb : 1 ≤ b) : r / b ≤ V (2^b) := by
    have h := hM (2^b) ((show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) hb))
    rw [totient_primorial_div,_root_.primeFactors_primorial,Nat.cast_pow,Real.log_pow] at h
    rw [V_eq_prod]
    unfold r
    push_cast at h
    refine (show c / Real.log 2 / b ≤ c / ((b:ℝ)*Real.log 2) from le_of_eq (by rw [div_div,mul_comm (Real.log 2)])).trans (h.trans_eq ?_)
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero
      field_simp
  obtain ⟨M,hM'⟩ := exists_nat_gt (8*C/r)
  let W : ℕ := 64+24*(2^M)^2
  refine ⟨M,2^(2^W),?_⟩
  intro n hn B L
  let v := Nat.log 2 L
  let a := exponent M v
  let A : ℕ := 2^a
  have hl : 2^W ≤ L := Nat.le_log_of_pow_le (by decide) hn
  have hw : W ≤ v := Nat.le_log_of_pow_le (by decide) hl
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hl0 : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hf : 4*B ≤ n := by
    change 4*2^(exponent M (exponent M v)) ≤ n
    rw [mul_comm,show (4:ℕ)=2^2 by decide,← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (((Nat.add_le_add_left (by unfold W at hw; omega : 2 ≤ v) _).trans (fit (M:=M) hw)).trans
      (Nat.pow_log_le_self 2 hl0.ne'))).trans (Nat.pow_log_le_self 2 hn0.ne')
  have hstep (x : ℕ) : x+2 ≤ exponent M x := by
    have h : x+6 ≤ 2^M*(x+6) := Nat.le_mul_of_pos_left _ (by positivity)
    unfold exponent
    nlinarith
  have hvl : L < 2^(v+1) := Nat.lt_pow_succ_log_self (by decide) L
  have ha : L ≤ A := hvl.le.trans (Nat.pow_le_pow_right (by decide) (by have := hstep v; omega))
  have hb : 4*A ≤ B := by
    unfold A
    rw [mul_comm,show (4:ℕ)=2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (hstep a)
  refine ⟨hf,?_⟩
  intro D hD hd
  refine narrow_pincer rfl ha (hb.trans hD) hd ?_ ?_
  · intro X hx
    refine cutoff_strip (M:=M) (k:=a+6) hr hv ((div_lt_iff₀ hr).mp hM') (by omega) ?_ hD hx
    rw [show a+6-1=a+5 by omega,pow_add]
    change 8*A < A*32
    have : 0 < A := by unfold A; positivity
    omega
  · intro X hx
    refine cutoff_strip (M:=M) (k:=v+6) hr hv ((div_lt_iff₀ hr).mp hM') (by omega) ?_ le_rfl hx
    rw [show v+6-1=v+1+4 by omega,pow_add]
    omega
theorem narrow_middle (hm : MertensLower) (C : ℝ) :
    ∃ M K : ℕ, ∀ n ≥ K, let B := radiusBound M n; let L := Nat.log 2 n;
      4*B ≤ n ∧ ∃ h, B ≤ h ∧ h ≤ 3*B ∧ LocalWindow C (n-h) L B.sqrt ∧ LocalWindow C (n+h) L B.sqrt := by
  obtain ⟨M,K,h⟩ := all_bands hm C
  refine ⟨M,K,?_⟩
  intro n hn
  obtain ⟨hf,hh⟩ := h n hn
  exact ⟨hf,hh _ le_rfl hf⟩

theorem fixed_middle (hm : MertensLower) (C : ℝ) :
    ∃ M K : ℕ, ∀ n ≥ K, let B := radiusBound M n; let L := Nat.log 2 n;
      4*B ≤ n ∧ ∃ h, B ≤ h ∧ h ≤ 3*B ∧ Window C (n-h) L ∧ Window C (n+h) L := by
  obtain ⟨M,K,hk⟩ := narrow_middle hm C
  refine ⟨M,K,?_⟩
  intro n hn
  obtain ⟨hf,h,hl,hu,ha,hb⟩ := hk n hn
  exact ⟨hf,h,hl,hu,ha.window,hb.window⟩

end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.pincer
#print axioms Erdos460.HeightSieve.fixed_middle

namespace Erdos460.HeightSieve
theorem many_fit (M J : ℕ) :
    ∃ K : ℕ, ∀ n ≥ K, 4*(4^J * radiusBound M n) ≤ n := by
  let W : ℕ := 64+24*(2^M)^2 + (2*J+2)
  refine ⟨2^(2^W),?_⟩
  intro n hn
  let v := Nat.log 2 (Nat.log 2 n)
  have hl : 2^W ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hw : W ≤ v := Nat.le_log_of_pow_le (by decide) hl
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hl0 : 0 < Nat.log 2 n := lt_of_lt_of_le (by positivity) hl
  have h1 : 2*J+2 ≤ v := by unfold W at hw; omega
  have hstrong := (Nat.add_le_add_left h1 (exponent M (exponent M v))).trans
    (fit (M:=M) (by unfold W at hw; omega))
  change 4*(4^J * 2^exponent M (exponent M v)) ≤ n
  rw [← mul_assoc,mul_comm _ (2^exponent M (exponent M v)),
    show 4*4^J=2^(2*J+2) by rw [pow_add,pow_mul]; ring,← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (hstrong.trans (Nat.pow_log_le_self 2 hl0.ne'))).trans
    (Nat.pow_log_le_self 2 hn0.ne')
end Erdos460.HeightSieve
