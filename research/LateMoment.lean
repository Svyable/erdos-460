import research.PackedChallenge

/-!
Same-endpoint rough forcing and all even orders of the moment comparison.
The analytic estimates for joint cylinder counts are separate inputs.
-/
namespace Erdos460.Packed.Late
open Erdos460.Acquisition
open Classical

def Rough (n d : Nat) : Prop :=
  d < n ∧ ∀ p, Prime p → p ∣ n-d → d < p

theorem forced {n d : Nat} {S : Nat → Prop} (hs : Greedy n S)
    (hd : Rough n d) : S d := by
  apply (hs d).mpr
  refine ⟨hd.1,fun b hb _ => ?_⟩
  have hn := hd.1
  apply (coprime_iff_no_common_prime (by omega)).mpr
  intro p hp h h'
  have ht := Nat.dvd_sub h' h
  rw [show n-b-(n-d) = d-b by omega] at ht
  have := Nat.le_of_dvd (by omega : 0 < d-b) ht
  have := hd.2 p hp h
  omega

noncomputable def mass (A B n : Nat) :=
  total (B+1) (bill fun d => 0 < d ∧ A ≤ d ∧ Rough n d)

theorem mass_le {n A B : Nat} {S : Nat → Prop} (hs : Greedy n S)
    (hb : B < n) : mass A B n ≤ total n (bill fun d => A ≤ d ∧ positive S d) := by
  apply Rat.le_trans _ (extend (show B+1 ≤ n by omega) (fun j => ?_))
  · apply mono
    intro d _
    by_cases h : 0 < d ∧ A ≤ d ∧ Rough n d
    · have ht : A ≤ d ∧ positive S d := ⟨h.2.1,h.1,forced hs h.2.2⟩
      simp only [bill,ite_eq_left h,ite_eq_left ht,Rat.le_refl]
    · rw [bill,ite_eq_right h,bill]
      split
      · next hh => exact Rat.le_of_lt (wpos hh.2.1)
      · exact Rat.le_refl
  · rw [bill]
    split
    · next hh => exact Rat.le_of_lt (wpos hh.2.1)
    · exact Rat.le_refl

theorem prefix_plus_mass {n A B : Nat} {S : Nat → Prop} (hs : Greedy n S)
    (ha : A ≤ n) (hb : B < n) :
    greedyCost A S + mass A B n ≤ greedyCost n S := by
  rw [← actual_cost,← actual_cost]
  have splitSum : total A (bill (positive S)) +
      total n (bill fun d => A ≤ d ∧ positive S d) = total n (bill (positive S)) := by
    clear hs hb
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
    clear ha
    induction i with
    | zero =>
      rw [Nat.add_zero]
      rw [eqsum (g := fun _ => 0) (f := bill fun d => A ≤ d ∧ positive S d)
        (fun d hd => by simp [bill,Nat.not_le.mpr hd]),zeros,Rat.add_zero]
    | succ i ih =>
      have hm : A ≤ A+i := by omega
      rw [← Nat.add_assoc]
      simp only [total]
      rw [← Rat.add_assoc,ih]
      simp [bill,hm]
  exact Rat.le_trans (Rat.add_le_add_left.mpr (mass_le hs hb)) (by rw [splitSum]; exact Rat.le_refl)

structure Law where
  size : Nat
  wt : Nat → Rat
  pos : ∀ i, i < size → 0 ≤ wt i

def Law.mean (l : Law) (f : Nat → Rat) := total l.size (fun i => l.wt i * f i)

theorem scale_total (n : Nat) (x : Rat) (f : Nat → Rat) :
    total n (fun j => x * f j) = x * total n f := by
  induction n with
  | zero => simp [total,Rat.mul_zero]
  | succ n ih => rw [total,ih,total,Rat.mul_add]

theorem law_expand (l : Law) (m : Nat) (c g : Nat → Rat) (f : Nat → Nat → Rat) :
    l.mean (fun i => g i * total m (fun d => c d * f d i)) =
      total m (fun d => c d * l.mean (fun i => g i * f d i)) := by
  unfold Law.mean
  simp only [← scale_total]
  rw [swap]
  exact eqsum fun _ _ => eqsum fun _ _ => by grind

/-- All words of length k, with repetitions. The constant slot pads shorter words. -/
def close (l r : Law) (m : Nat) (f h : Nat → Nat → Rat) (e : Rat) :
    Nat → (Nat → Rat) → (Nat → Rat) → Prop
  | 0, g, t => l.mean g ≤ r.mean t + e ∧ r.mean t ≤ l.mean g + e
  | k+1, g, t => ∀ d, d < m →
      close l r m f h e k (fun i => g i * f d i) (fun i => t i * h d i)

def score (m : Nat) (c : Nat → Rat) (f : Nat → Nat → Rat) (i : Nat) :=
  total m (fun d => c d * f d i)

theorem signed_term {x y c b a : Rat} (h : x ≤ y+a) (j : y ≤ x+a)
    (ha : 0 ≤ a) (hc : c ≤ b) (hn : -c ≤ b) : c*x ≤ c*y + a*b := by
  rcases (Rat.le_total : 0 ≤ c ∨ c ≤ 0) with hp|hp
  · have := Rat.mul_le_mul_of_nonneg_left h hp
    have := Rat.mul_le_mul_of_nonneg_left hc ha
    grind
  · have := Rat.mul_le_mul_of_nonneg_left j (show 0 ≤ -c by grind)
    have := Rat.mul_le_mul_of_nonneg_left hn ha
    grind

theorem compare_words {l r : Law} {m : Nat} {f h : Nat → Nat → Rat}
    {e : Rat} {c b : Nat → Rat} (he : 0 ≤ e)
    (hc : ∀ d, d < m → c d ≤ b d ∧ -(c d) ≤ b d)
    {k : Nat} {g t : Nat → Rat} (hw : close l r m f h e k g t) :
    let x := l.mean (fun i => g i * score m c f i ^ k)
    let y := r.mean (fun i => t i * score m c h i ^ k)
    x ≤ y + e * total m b ^ k ∧ y ≤ x + e * total m b ^ k := by
  have hb := nonneg (n:=m) (f:=b) fun d hd => by
    obtain ⟨_,_⟩ := hc d hd
    grind
  induction k generalizing g t with
  | zero =>
    simp only [Rat.pow_zero,Rat.mul_one]
    exact hw
  | succ k ih =>
    have id (s : Law) (u : Nat → Rat) (v : Nat → Nat → Rat) :
        s.mean (fun i => u i * score m c v i ^ (k+1)) =
        total m (fun d => c d * s.mean (fun i => u i * v d i * score m c v i ^ k)) := by
      have a := law_expand s m c (fun i => u i * score m c v i ^ k) v
      simp only [Rat.pow_succ,← Rat.mul_assoc]
      rw [show (fun i => u i * score m c v i ^ k * score m c v i) =
          (fun i => (u i * score m c v i ^ k) * total m (fun d => c d * v d i)) from rfl,a]
      exact eqsum fun _ _ => congrArg _ (congrArg s.mean (funext fun i => by grind))
    have ha := Rat.mul_nonneg he (Rat.pow_nonneg (n:=k) hb)
    simp only [id]
    rw [Rat.pow_succ,← Rat.mul_assoc]
    rw [← scale_total,← add,← add]
    constructor
    · apply mono
      intro d hd
      obtain ⟨u,v⟩ := ih (hw d hd)
      exact signed_term u v ha (hc d hd).1 (hc d hd).2
    · apply mono
      intro d hd
      obtain ⟨u,v⟩ := ih (hw d hd)
      exact signed_term v u ha (hc d hd).1 (hc d hd).2

theorem pow_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (k : Nat) : x^k ≤ y^k := by
  induction k with
  | zero => simp only [Rat.pow_zero,Rat.le_refl]
  | succ k ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans hx h)))

theorem even_nn (x : Rat) (k : Nat) : 0 ≤ x^(2*k) := by
  induction k with
  | zero => simp; decide
  | succ k ih =>
    rw [Nat.mul_succ,Rat.pow_succ,Rat.pow_succ,Rat.mul_assoc]
    apply Rat.mul_nonneg ih
    rcases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with h|h
    · exact Rat.mul_nonneg h h
    · have e : 0 ≤ -x := by grind
      have := Rat.mul_nonneg e e
      grind

noncomputable def charge (A : Nat) (t : Rat) (d : Nat) : Rat :=
  if d = 0 then t else if A ≤ d then -w d else 0

noncomputable def budget (A : Nat) (t : Rat) (d : Nat) : Rat :=
  if d = 0 then t else if A ≤ d then w d else 0

noncomputable def obs (N : Nat → Nat) (d i : Nat) : Rat :=
  if d = 0 ∨ Rough (N i) d then 1 else 0

theorem charge_bound {t : Rat} (ht : 0 ≤ t) (A d : Nat) :
    charge A t d ≤ budget A t d ∧ -charge A t d ≤ budget A t d := by
  by_cases h : d = 0
  · simp only [charge,budget,ite_eq_left h]; grind
  · have := wpos (show 0 < d by omega)
    unfold charge budget
    grind

theorem score_eq (N : Nat → Nat) (A B i : Nat) (t : Rat) :
    score (B+1) (charge A t) (obs N) i = t - mass A B (N i) := by
  unfold score mass
  induction B with
  | zero => simp [total,charge,obs,bill]; grind
  | succ B ih =>
    simp only [total] at ih ⊢
    simp only [charge,obs,bill] at ih ⊢
    grind

/-- Weight of endpoints whose actual greedy increment is at most C. -/
noncomputable def bad (N : Nat → Nat) (S : Nat → Nat → Prop)
    (A : Nat) (C : Rat) (i : Nat) : Rat :=
  if greedyCost (N i) (S i) ≤ greedyCost A (S i) + C then 1 else 0

theorem late_moment {l r : Law} {A B k : Nat} {t C e : Rat}
    {N : Nat → Nat} {S : Nat → Nat → Prop} {h : Nat → Nat → Rat}
    (hs : ∀ i, i < l.size → Greedy (N i) (S i)) (ha : A ≤ B)
    (hb : ∀ i, i < l.size → B < N i)
    (ht : 0 ≤ t) (hc : C ≤ t) (he : 0 ≤ e)
    (hw : close l r (B+1) (obs N) h e (2*k) (fun _ => 1) (fun _ => 1)) :
    (t-C)^(2*k) * l.mean (bad N S A C) ≤
      r.mean (fun i => score (B+1) (charge A t) h i ^ (2*k)) +
      e * total (B+1) (budget A t) ^ (2*k) := by
  have hm := (compare_words (c:=charge A t) (b:=budget A t) he
    (fun d _ => charge_bound ht A d) hw).1
  simp only [Rat.one_mul] at hm
  apply Rat.le_trans _ hm
  unfold Law.mean
  rw [← scale_total]
  apply mono
  intro i hi
  change _ ≤ l.wt i * score (B+1) (charge A t) (obs N) i ^ (2*k)
  rw [← Rat.mul_assoc,Rat.mul_comm _ (l.wt i),Rat.mul_assoc,score_eq]
  apply Rat.mul_le_mul_of_nonneg_left _ (l.pos i hi)
  unfold bad
  split
  · next hy =>
    rw [Rat.mul_one]
    have hh := hb i hi
    have := prefix_plus_mass (A:=A) (hs i hi) (by omega) hh
    exact pow_mono (by grind) (by grind) _
  · rw [Rat.mul_zero]
    exact even_nn _ _

/-- Exact unaveraged certificate. The error bound must beat one atom. -/
theorem all_good {l : Law} {A k : Nat} {t C E : Rat}
    {N : Nat → Nat} {S : Nat → Nat → Prop}
    (hp : (t-C)^(2*k) * l.mean (bad N S A C) ≤ E)
    {i : Nat} (hi : i < l.size) (he : E < (t-C)^(2*k) * l.wt i) :
    greedyCost A (S i) + C < greedyCost (N i) (S i) := by
  apply Rat.not_le.mp
  intro hf
  have h := one_le (f:=fun j => l.wt j * bad N S A C j) hi (fun j hj => by
    unfold bad
    split
    · rw [Rat.mul_one]; exact l.pos j hj
    · rw [Rat.mul_zero]; exact Rat.le_refl)
  rw [show bad N S A C i = 1 by simp [bad,hf],Rat.mul_one] at h
  exact Rat.not_le.mpr he (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left h (even_nn _ _)) hp)


/-- A predictor may vary with the same endpoint. In applications, freeze
the congruences up to y and retain the exact small-prime mask at every d. -/
noncomputable def weights (A d : Nat) : Rat :=
  if 0 < d ∧ A ≤ d then w d else 0

noncomputable def actual (N : Nat → Nat) (d i : Nat) : Rat :=
  if Rough (N i) d then 1 else 0

def diff (u f : Nat → Nat → Rat) (d i : Nat) := u d i - f d i

theorem score_diff (N : Nat → Nat) (A B i : Nat) (u : Nat → Nat → Rat) :
    score (B+1) (weights A) (diff u (actual N)) i =
      score (B+1) (weights A) u i - mass A B (N i) := by
  unfold score mass
  induction B with
  | zero => simp [total,weights,bill]; grind
  | succ B ih =>
    simp only [total] at ih ⊢
    rw [show weights A (B+1) * diff u (actual N) (B+1) i =
        weights A (B+1) * u (B+1) i -
        bill (fun d => 0 < d ∧ A ≤ d ∧ Rough (N i) d) (B+1) by
          unfold weights diff actual bill
          grind]
    grind

/-- Transfer around a moving predictor. Only the discrepancy on products of
residuals is needed. No independence between the predictor and the data. -/
theorem moving_moment {l r : Law} {A B k : Nat} {C e gap : Rat}
    {N : Nat → Nat} {S : Nat → Nat → Prop} {u v : Nat → Nat → Rat}
    (hs : ∀ i, i < l.size → Greedy (N i) (S i)) (ha : A ≤ B)
    (hb : ∀ i, i < l.size → B < N i)
    (hg : 0 ≤ gap) (he : 0 ≤ e)
    (floorBound : ∀ i, i < l.size → C + gap ≤ score (B+1) (weights A) u i)
    (hw : close l r (B+1) (diff u (actual N)) v e (2*k) (fun _ => 1) (fun _ => 1)) :
    gap^(2*k) * l.mean (bad N S A C) ≤
      r.mean (fun i => score (B+1) (weights A) v i ^ (2*k)) +
      e * total (B+1) (weights A) ^ (2*k) := by
  have hc : ∀ d, d < B+1 → weights A d ≤ weights A d ∧ -weights A d ≤ weights A d := by
    intro d _
    rw [weights]
    split
    · next h =>
      have := wpos h.1
      grind
    · grind
  have hm := (compare_words he hc hw).1
  simp only [Rat.one_mul] at hm
  apply Rat.le_trans _ hm
  unfold Law.mean
  rw [← scale_total]
  apply mono
  intro i hi
  change _ ≤ l.wt i * score (B+1) (weights A) (diff u (actual N)) i ^ (2*k)
  rw [← Rat.mul_assoc,Rat.mul_comm _ (l.wt i),Rat.mul_assoc,score_diff]
  apply Rat.mul_le_mul_of_nonneg_left _ (l.pos i hi)
  unfold bad
  split
  · next hy =>
    rw [Rat.mul_one]
    have hh := hb i hi
    have fl := floorBound i hi
    have := prefix_plus_mass (A:=A) (hs i hi) (by omega) hh
    exact pow_mono hg (by grind) _
  · rw [Rat.mul_zero]
    exact even_nn _ _


/-- At each offset test either the prediction term or the observed term.
Both terms may already include a deterministic factor in [0,1]. -/
def mixed (l r : Law) (m : Nat) (u f v h : Nat → Nat → Rat) (e : Rat) :
    Nat → (Nat → Rat) → (Nat → Rat) → Prop
  | 0, g, t => l.mean g ≤ r.mean t + e ∧ r.mean t ≤ l.mean g + e
  | k+1, g, t => ∀ d, d < m →
      mixed l r m u f v h e k (fun i => g i * u d i) (fun i => t i * v d i) ∧
      mixed l r m u f v h e k (fun i => g i * f d i) (fun i => t i * h d i)

theorem mean_sub (l : Law) (f g : Nat → Rat) :
    l.mean (fun i => f i - g i) = l.mean f - l.mean g := by
  unfold Law.mean
  induction l.size with
  | zero => simp [total]; grind
  | succ i ih => rw [total,ih,total,total]; grind

theorem close_sub {l r : Law} {m k : Nat} {f h : Nat → Nat → Rat}
    {e : Rat} {a b c d : Nat → Rat}
    (h1 : close l r m f h e k a b) (h2 : close l r m f h e k c d) :
    close l r m f h (e+e) k (fun i => a i - c i) (fun i => b i - d i) := by
  induction k generalizing a b c d with
  | zero =>
    simp only [close,mean_sub] at *
    grind
  | succ k ih =>
    intro p hp
    simp only [show ∀ x y z : Rat, (x-y)*z=x*z-y*z by intros; grind]
    exact ih (h1 p hp) (h2 p hp)

theorem mixed_to_close {l r : Law} {m k : Nat} {u f v h : Nat → Nat → Rat}
    {e : Rat} {g t : Nat → Rat} (hc : mixed l r m u f v h e k g t) :
    close l r m (diff u f) (diff v h) (e * 2^k) k g t := by
  induction k generalizing g t with
  | zero =>
    rw [Rat.pow_zero,Rat.mul_one]
    exact hc
  | succ k ih =>
    intro d hd
    obtain ⟨a,b⟩ := hc d hd
    rw [show e * 2^(k+1) = e * 2^k + e * 2^k by rw [Rat.pow_succ]; grind]
    simp only [diff,show ∀ x y z : Rat, x*(y-z)=x*y-x*z by intros; grind]
    exact close_sub (ih a) (ih b)

end Erdos460.Packed.Late
#print axioms Erdos460.Packed.Late.forced
#print axioms Erdos460.Packed.Late.mass_le
#print axioms Erdos460.Packed.Late.prefix_plus_mass
#print axioms Erdos460.Packed.Late.scale_total
#print axioms Erdos460.Packed.Late.law_expand
#print axioms Erdos460.Packed.Late.signed_term
#print axioms Erdos460.Packed.Late.compare_words
#print axioms Erdos460.Packed.Late.pow_mono
#print axioms Erdos460.Packed.Late.even_nn
#print axioms Erdos460.Packed.Late.charge_bound
#print axioms Erdos460.Packed.Late.score_eq
#print axioms Erdos460.Packed.Late.late_moment
#print axioms Erdos460.Packed.Late.all_good
#print axioms Erdos460.Packed.Late.score_diff
#print axioms Erdos460.Packed.Late.moving_moment
#print axioms Erdos460.Packed.Late.mean_sub
#print axioms Erdos460.Packed.Late.close_sub
#print axioms Erdos460.Packed.Late.mixed_to_close
