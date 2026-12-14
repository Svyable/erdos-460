import research.LateMoment
import research.SharedPrimeBudget
import research.«shift-tail».ShiftTail

/-! Forward transport, and an obstruction beyond any fixed shift or cutoff. -/
namespace Erdos460.Packed.Amplify
open Erdos460.Acquisition Erdos460.Acquisition.ShiftTail
open Classical Late

theorem cut (n m : Nat) (f : Nat → Rat) :
    total (n+m) f = total n f + total m (fun j => f (n+j)) := by
  induction m with
  | zero => simp [total,Rat.add_zero]
  | succ m ih => rw [← Nat.add_assoc,total,ih,total,Rat.add_assoc]

theorem constant (n : Nat) (x : Rat) : total n (fun _ => x) = (n:Rat)*x := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Rat.natCast_add,show ((1:Nat):Rat) = 1 from rfl,Rat.add_mul,Rat.one_mul]

theorem inject {n k : Nat} (f g : Nat → Rat) (a : Nat → Nat)
    (hi : ∀ i, i < k → a i < n) (hinj : ∀ i j, a i = a j → i=j)
    (hn : ∀ d, 0 ≤ g d) (hh : ∀ i, i < k → f i ≤ g (a i)) :
    total k f ≤ total n g := by
  let t (i d : Nat) : Rat := if d = a i then g d else 0
  have he : total k f ≤ total k (fun i => total n (t i)) := by
    apply mono
    intro i h
    rw [single (hi i h) (fun j _ hne => by simp [t,hne])]
    simpa [t] using hh i h
  rw [swap] at he
  apply Rat.le_trans he
  apply mono
  intro d _
  by_cases hd : ∃ i, i < k ∧ d = a i
  · obtain ⟨i,h,rfl⟩ := hd
    rw [single h (fun j _ hne => by simp [t,show a i ≠ a j from fun e => hne (hinj _ _ e.symm)])]
    simp only [t,ite_eq_left rfl,Rat.le_refl]
  · rw [eqsum (g:=fun _ => 0) (fun i h => by simp [t,show d ≠ a i from fun e => hd ⟨i,h,e⟩]),zeros]
    exact hn _

def wheel : Nat → Nat
  | 0 => 2
  | n+1 => wheel n * (n+1)

theorem wheel_spec (n : Nat) : 0 < wheel n ∧ Wheel (wheel n) n ∧ 2 ∣ wheel n := by
  induction n with
  | zero =>
    refine ⟨by decide,fun p hp _ => ?_,by decide⟩
    have := hp.1
    omega
  | succ n ih =>
    rw [wheel]
    refine ⟨Nat.mul_pos ih.1 (by omega),?_,Nat.dvd_mul_right_of_dvd ih.2.2 _⟩
    intro p hp h
    by_cases he : p=n+1
    · subst p; exact Nat.dvd_mul_left ..
    exact Nat.dvd_mul_right_of_dvd (ih.2.1 p hp (by omega)) _

theorem harmonic_stride {q : Nat} (hq : 0 < q) (k : Nat) :
    (k:Rat)*w (q*2) ≤ total (2^k) (fun i => w (q*i+1)) := by
  induction k with
  | zero => simp [total,w]; decide +kernel
  | succ k ih =>
    have h : w (q*2) ≤ total (2^k) (fun i => w (q*(2^k+i)+1)) := by
      apply Rat.le_trans _ (mono (f:=fun _ => w (q*2*2^k)) (fun i hi => ?_))
      · rw [constant,Shared.wprod (q*2) (2^k),Rat.mul_comm (w (q*2)) (w (2^k)),← Rat.mul_assoc]
        have hp := Rat.natCast_pos.mpr (show 0 < (2:Nat)^k from Nat.pow_pos (by decide))
        have h1 : ((2^k:Nat):Rat)*w (2^k) = 1 := by
          rw [Rat.mul_comm,w,Rat.div_mul_cancel (Rat.lt_iff_le_and_ne.mp hp).2.symm]
        rw [h1,Rat.one_mul]
        exact Rat.le_refl
      · apply wmono (by omega)
        rw [Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hq
    rw [Nat.pow_succ,Nat.mul_two (2^k),cut,Rat.natCast_add,show ((1:Nat):Rat) = 1 from rfl,Rat.add_mul,Rat.one_mul]
    exact Rat.le_trans (Rat.add_le_add_right.mpr ih) (Rat.add_le_add_left.mpr h)

theorem free_large {q : Nat} (hq : 0 < q) :
    ∃ z, 1 ≤ z ∧ (2:Rat) ≤ total (z+1) (bill (Shared.Free (q+1))) := by
  let k := 4*q
  refine ⟨q*2^k+1,by omega,?_⟩
  have h := harmonic_stride hq k
  have h2 : (k:Rat)*w (q*2) = 2 := by
    change ((4*q:Nat):Rat)*w (q*2) = 2
    have hp := Rat.natCast_pos.mpr (Nat.mul_pos hq (by decide : 0 < 2))
    have e := Rat.div_mul_cancel (a:=(1:Rat)) (Rat.lt_iff_le_and_ne.mp hp).2.symm
    unfold w
    rw [Rat.natCast_mul,Rat.natCast_mul] at *
    grind
  rw [h2] at h
  apply Rat.le_trans h
  apply inject _ _ (fun i => q*i+1)
  · intro i hi
    have := Nat.mul_lt_mul_of_pos_left hi hq
    omega
  · intro i j he; exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel he)
  · exact Shared.free_nn _
  · intro i _
    have hf : Shared.Free (q+1) (q*i+1) := by
      refine ⟨by omega,?_⟩
      rw [Nat.add_sub_cancel]
      apply (coprime_iff_no_common_prime (by omega)).mpr
      intro p hp hd hpq
      have := (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd hpq i)).mpr hd
      have := Nat.dvd_one.mp this
      have := hp.1
      omega
    rw [bill,ite_eq_left hf]
    exact Rat.le_refl

noncomputable def primesAfter (u : Nat) := bill (fun p => Prime p ∧ u < p)

theorem prime_nonneg (u p : Nat) : 0 ≤ primesAfter u p := by
  unfold primesAfter bill
  split
  · next h => exact Rat.le_of_lt (wpos (by have := h.1.1; omega))
  · exact Rat.le_refl

/-- Force a fresh block of primes with no appeal to any analytic theorem. -/
theorem next_block (u : Nat) :
    ∃ z, u < z ∧ (1:Rat) ≤ 3 * total z (primesAfter u) := by
  obtain ⟨hq,hw,he⟩ := wheel_spec u
  obtain ⟨z,hz,hl⟩ := free_large hq
  let T := fun i : Nat => i ≠ 1
  let n := wheel u + 1
  have h := Shared.free_bound (T:=T) (n:=n) hz
  have hb : (1:Rat) ≤ 3 * total (z+1) (Shared.missing n T z) := by
    apply Rat.le_of_mul_le_mul_right _ (show 0 < total (z+1) (bill (Shared.Free n)) by
      unfold n; grind)
    change (2:Rat) ≤ total (z+1) (bill (Shared.Free n)) at hl
    have ht : (3/2:Rat)+(3/2:Rat)=3 := by decide +kernel
    grind
  refine ⟨z+1+u,by omega,Rat.le_trans hb ?_⟩
  apply Rat.mul_le_mul_of_nonneg_left _ (by decide +kernel)
  apply Rat.le_trans _ (extend (show z+1 ≤ z+1+u by omega) (prime_nonneg u))
  apply mono
  intro p _
  rw [Shared.missing]
  split
  · next h' =>
    have hp := h'.1
    have h1 := hp.1
    have hu : u < p := by
      apply Classical.byContradiction; intro hpu
      apply h'.2.2
      have he2 := Nat.mod_eq_zero_of_dvd he
      refine ⟨?_,by simp [T],?_,by unfold T; omega⟩
      · unfold n
        omega
      · rw [show n-1=wheel u by unfold n; omega]
        exact hw p hp (by omega)
    rw [primesAfter,bill,ite_eq_left (show Prime p ∧ u < p from ⟨hp,hu⟩)]
    exact wmono (by omega) (by omega)
  · exact prime_nonneg _ _

theorem supply (u C : Nat) :
    ∃ z, u < z ∧ (C:Rat) ≤ 3 * total z (primesAfter u) := by
  induction C with
  | zero =>
    refine ⟨u+1,by omega,?_⟩
    rw [show ((0:Nat):Rat)=0 from rfl]
    exact Rat.mul_nonneg (by decide +kernel) (nonneg fun p _ => prime_nonneg u p)
  | succ C ih =>
    obtain ⟨v,hv,hl⟩ := ih
    obtain ⟨z,hz,hu⟩ := next_block v
    let g := fun p => if p < v then primesAfter u p else 0
    have hg : total z g = total v (primesAfter u) := by
      rw [show z=v+(z-v) by omega,cut]
      rw [eqsum (n:=v) (g:=primesAfter u) (fun i hi => by simp [g,hi])]
      rw [eqsum (n:=z-v) (g:=fun _ => 0) (fun i _ => by simp [g,show ¬v+i < v by omega]),zeros,Rat.add_zero]
    have h : total v (primesAfter u) + total z (primesAfter v) ≤ total z (primesAfter u) := by
      rw [← hg,← add]
      apply mono
      intro p _
      by_cases h : p < v
      · simp only [g,ite_eq_left h]
        have : primesAfter v p = 0 := by simp [primesAfter,bill,show ¬ v < p by omega]
        rw [this,Rat.add_zero]
        exact Rat.le_refl
      · simp only [g,ite_eq_right h,Rat.zero_add]
        by_cases h' : Prime p ∧ v < p
        · have h'' : Prime p ∧ u < p := ⟨h'.1,by omega⟩
          simp only [primesAfter,bill,ite_eq_left h',ite_eq_left h'',Rat.le_refl]
        · rw [show primesAfter v p = 0 by simp [primesAfter,bill,h']]
          exact prime_nonneg _ _
    refine ⟨z,by omega,?_⟩
    rw [Rat.natCast_add,show ((1:Nat):Rat) = 1 from rfl]
    grind

/-- Predicate weights in the half-open window [a,b). -/
noncomputable def window (a b : Nat) (P : Nat → Prop) :=
  total b (bill fun d => 0 < d ∧ a ≤ d ∧ P d)

noncomputable def roughSum (n : Nat) := window 1 n (Rough n)

noncomputable def proper (n : Nat) (S : Nat → Prop) (a : Nat) :=
  window a n (fun d => S d ∧ ¬ Rough n d)

theorem bill_nn (P : Nat → Prop) (d : Nat) :
    0 ≤ bill (fun j => 0 < j ∧ P j) d := by
  unfold bill
  split
  · next h => exact Rat.le_of_lt (wpos h.1)
  · exact Rat.le_refl

theorem window_mono {a b u v : Nat} {P Q : Nat → Prop}
    (h : b ≤ v) (hi : ∀ d, 0 < d → a ≤ d → d < b → P d → u ≤ d ∧ Q d) :
    window a b P ≤ window u v Q := by
  apply Rat.le_trans _ (extend (f:=bill fun d => 0 < d ∧ u ≤ d ∧ Q d) h (bill_nn _))
  apply mono
  intro d hd
  rw [bill]
  split
  · next hp =>
      rw [bill,ite_eq_left (And.intro hp.1 (hi d hp.1 hp.2.1 hd hp.2.2))]
      exact Rat.le_refl
  · exact bill_nn _ _

theorem split_cost {n : Nat} {S : Nat → Prop} (hs : Greedy n S) (a : Nat) :
    window a n S = window a n (Rough n) + proper n S a := by
  unfold proper window
  rw [← add]
  apply eqsum
  intro d _
  have h : Rough n d → S d := forced hs
  unfold bill
  grind

/-- Transport to every later endpoint at once. Marks stay fixed, the
offset and roughness threshold both increase by h. -/
theorem transport (n h a : Nat) (ha : 0 < a) :
    window (h+a) (n+h) (Rough (n+h)) ≤ window a n (Rough n) := by
  unfold window
  rw [Nat.add_comm n h,cut]
  rw [eqsum (n:=h) (g:=fun _ => 0) (fun i hi => by
    simp [bill,show ¬h+a ≤ i by omega]),zeros,Rat.zero_add]
  apply mono
  intro i hi
  rw [bill]
  split
  · next hd =>
    have hr : Rough n i := by
      refine ⟨hi,fun p hp hpd => ?_⟩
      have := hd.2.2.2 p hp (by rwa [show h+n-(h+i)=n-i by omega])
      omega
    have hu : 0 < i ∧ a ≤ i ∧ Rough n i := ⟨by omega,by omega,hr⟩
    rw [bill,ite_eq_left hu]
    exact wmono hu.1 (by omega)
  · exact bill_nn _ _

theorem whole {n : Nat} {S : Nat → Prop} :
    window 1 n S = greedyCost n S := by
  rw [← actual_cost]
  apply eqsum
  intro d _
  have he : (0 < d ∧ 1 ≤ d ∧ S d) ↔ positive S d := by unfold positive; grind
  simp only [bill,he]

theorem window_nn (a b : Nat) (P : Nat → Prop) : 0 ≤ window a b P :=
  nonneg fun _ _ => bill_nn _ _

/-- This implication concerns the actual full sums, without restarting the scan. -/
theorem propagate {n h : Nat} {S T : Nat → Prop} (hs : Greedy n S)
    (ht : Greedy (n+h) T) (hn : 0 < n) :
    greedyCost (n+h) T ≤ greedyCost n S + greedyCost (h+1) T + proper (n+h) T (h+1) := by
  have hl := transport n h 1 (by decide)
  have hr := split_cost hs 1
  rw [whole] at hr
  have ht' := split_cost ht (h+1)
  have exactSum : greedyCost (n+h) T = greedyCost (h+1) T + window (h+1) (n+h) T := by
    rw [← whole,← whole]
    unfold window
    rw [show n+h = (h+1)+(n-1) by omega,cut,cut (h+1) (n-1)]
    rw [eqsum (n:=h+1) (f:=bill fun d => 0 < d ∧ h+1 ≤ d ∧ T d)
      (g:=fun _ => 0) (fun d hd => by simp [bill,show ¬ h+1 ≤ d by omega]),zeros,Rat.zero_add]
    apply congrArg (fun x : Rat => total (h+1) (bill fun d => 0<d ∧ 1≤d ∧ T d) + x)
    apply eqsum
    intro d _
    simp [bill,show 1 ≤ h+1+d by omega,show h+1 ≤ h+1+d by omega]
  have nn : 0 ≤ proper n S 1 := window_nn ..
  grind

/-- Simultaneous sums over the same prime labels. -/
theorem right_mass {M Y H z a s : Nat} {S : Nat → Prop}
    (hw : Wheel M Y) (hm : Y < M) (hs : 2 ≤ s) (hh : s ≤ H)
    (hy : z + H ≤ Y) (hg : Greedy (M+s) S) :
    total z (primesAfter (H+a)) ≤
      2 * window a (Y+1) (fun d => S d ∧ ¬ Rough (M+s) d) := by
  unfold window
  rw [← Late.scale_total]
  have nn : ∀ d, 0 ≤ (2:Rat) * bill
      (fun j => 0 < j ∧ a ≤ j ∧ S j ∧ ¬ Rough (M+s) j) d :=
    fun d => Rat.mul_nonneg (by decide +kernel) (bill_nn _ d)
  apply inject _ _ (fun p => s+p) (fun p hp => by omega)
    (fun _ _ e => Nat.add_left_cancel e) nn
  intro p hp
  rw [primesAfter,bill]
  split
  · next h =>
    have hsp : s < p := by omega
    have hsel := positive_prime_forced hw hm hs hsp h.1 (by omega) hg
    have hn : ¬ Rough (M+s) (s+p) := by
      intro hr
      have hd : p ∣ M+s-(s+p) := by
        rw [show M+s-(s+p)=M-p by omega]
        exact Nat.dvd_sub (hw p h.1 (by omega)) (Nat.dvd_refl _)
      have := hr.2 p h.1 hd
      omega
    rw [bill,ite_eq_left (show 0<s+p ∧ a≤s+p ∧ S (s+p) ∧ ¬ Rough (M+s) (s+p)
        from ⟨by omega,by omega,hsel,hn⟩)]
    have hle := wmono (show 0<s+p by omega) (show s+p≤2*p by omega)
    rw [Shared.wprod,show w 2 = (1/2:Rat) by decide +kernel] at hle
    have hc : (2:Rat)*(1/2)=1 := by decide +kernel
    have hh' := Rat.mul_le_mul_of_nonneg_left hle (show (0:Rat) ≤ 2 by decide +kernel)
    rw [← Rat.mul_assoc,hc,Rat.one_mul] at hh'
    exact hh'
  · exact nn _

theorem left_mass {M Y H z a s : Nat}
    (hw : Wheel M Y) (hm : Y < M) (hs : 0 < s) (hh : s ≤ H)
    (hy : z + H ≤ Y) :
    total z (primesAfter (H+a)) ≤ window a (Y-s+1) (Rough (M-s)) := by
  let f := primesAfter (H+a)
  have hzero : total s f = 0 := by
    rw [eqsum (g:=fun _ => 0) (fun p hp => by
      simp [f,primesAfter,bill,show ¬ H+a < p by omega]),zeros]
  have h0 := extend (f:=f) (show z ≤ s+z by omega) (prime_nonneg _)
  rw [cut,hzero,Rat.zero_add] at h0
  apply Rat.le_trans h0
  apply Rat.le_trans _ (extend (f:=bill fun d => 0<d ∧ a≤d ∧ Rough (M-s) d)
      (show z ≤ Y-s+1 by omega) (bill_nn _))
  apply mono
  intro i hi
  unfold f primesAfter
  rw [bill]
  split
  · next hp =>
    have hr : Rough (M-s) i := by
      refine ⟨by omega,?_⟩
      have hr := negative_prime_rough hw hm hs (show s < s+i by omega) hp.1 (by omega)
      rwa [show s+i-s=i by omega] at hr
    rw [bill,ite_eq_left (show 0 < i ∧ a ≤ i ∧ Rough (M-s) i from ⟨by omega,by omega,hr⟩)]
    exact wmono (by omega) (by omega)
  · exact bill_nn _ _

theorem separate {a b c d : Nat} {P Q R : Nat → Prop} (h : b ≤ c) (hv : c ≤ d)
    (hp : ∀ i, 0 < i → a ≤ i → i < b → P i → R i)
    (hq : ∀ i, 0 < i → c ≤ i → i < d → Q i → R i) :
    window a b P + window c d Q ≤ window 1 d R := by
  have he : window a b P =
      total d (bill fun i => 0 < i ∧ a ≤ i ∧ P i ∧ i < b) := by
    rw [show d = b+(d-b) by omega,cut]
    rw [eqsum (n:=d-b) (g:=fun _ => 0) (fun j _ => by simp [bill,show ¬ b+j < b by omega]),
      zeros,Rat.add_zero]
    exact eqsum fun i hi => by simp [bill,hi]
  rw [he]
  unfold window
  rw [← add]
  apply mono
  intro i hi
  have nn : 0 ≤ bill (fun j => 0 < j ∧ 1 ≤ j ∧ R j) i := bill_nn _ _
  have hu := hp i
  have ht := hq i
  simp only [bill] at nn ⊢
  grind

/-- A quiet pair, an unbounded loss of full self-rough weight on its left,
and an unbounded gain over self-rough on its right. -/
structure Barrier (M Y H A : Nat) (C : Rat) : Prop where
  large : Y + H < M
  band : H + A + 2 ≤ Y
  quiet : ∀ i, 2 < i → i ≤ Y → ¬ selected M i ∧ ¬ selected (M+1) i
  left : ∀ s, 0 < s → s ≤ H →
    C ≤ window A (Y-s+1) (Rough (M-s)) ∧ roughSum M + C ≤ roughSum (M-s)
  right : ∀ s, 2 ≤ s → s ≤ H →
    C ≤ window A (Y+1) (fun d => selected (M+s) d ∧ ¬ Rough (M+s) d) ∧
    roughSum (M+s) + C ≤ greedyCost (M+s) (selected (M+s))
  empty : ∀ s, 2 ≤ s → s ≤ H → ∀ d, s+2 ≤ d → d ≤ Y → ¬ Rough (M+s) d

theorem left_drop {M Y H s A : Nat} (hw : Wheel M Y)
    (hm : Y+H < M) (hy : H+A+2 ≤ Y) (hs : 0<s) (hh : s≤H) :
    roughSum M + window A (Y-s+1) (Rough (M-s)) ≤ roughSum (M-s) + 1 := by
  have hb : roughSum M ≤ 1 + window (Y+1) M (Rough M) := by
    let f := bill (fun i => 0<i ∧ 1 ≤ i ∧ Rough M i)
    let g := bill (fun i => 0<i ∧ Y+1 ≤ i ∧ Rough M i)
    let one := fun i : Nat => if i=1 then (1:Rat) else 0
    have h1 : total M one = 1 := by
      rw [single (show 1 < M by omega) (fun j _ hj => by simp [one,hj])]
      simp [one]
    change total M f ≤ 1 + total M g
    rw [← h1,← add]
    apply mono
    intro i hi
    have aux : 0<i → i≤Y → Rough M i → i=1 := fun h0 hle hr =>
      (zero_shift_iff hw (by omega) h0 hle (selected_greedy M)).mp (forced (selected_greedy M) hr)
    have ht : w 1 = 1 := by decide +kernel
    have hn : 0 ≤ g i := bill_nn _ i
    simp only [f,g,bill,one] at hn ⊢
    grind
  have ht := transport (M-s) s (Y-s+1) (by omega)
  rw [show M-s+s=M by omega,show s+(Y-s+1)=Y+1 by omega] at ht
  have hd := separate (P:=Rough (M-s)) (Q:=Rough (M-s)) (R:=Rough (M-s))
    (a:=A) (b:=Y-s+1) (c:=Y-s+1) (d:=M-s) (by omega) (by omega)
    (fun _ _ _ _ v => v) (fun _ _ _ _ v => v)
  unfold roughSum at *
  grind

theorem barrier (H A C : Nat) :
    ∃ Y, ∀ M, Y + H < M → Wheel M Y → Barrier M Y H A C := by
  obtain ⟨z,hz,hc⟩ := supply (H+A+2) (6*(C+1))
  let Y := z+H
  have hband : H+A+2 ≤ Y := by unfold Y; omega
  have hq : 6*((C:Rat)+1) ≤ 3 * total z (primesAfter (H+A+2)) := by
    rw [Rat.natCast_mul,Rat.natCast_add,show ((6:Nat):Rat) = 6 from rfl,
      show ((1:Nat):Rat)=1 from rfl] at hc
    exact hc
  have hc0 : 0 ≤ (C:Rat) := Rat.natCast_nonneg
  refine ⟨Y,fun M hm hw => ⟨hm,hband,?_,?_,?_,?_⟩⟩
  · intro i hi he
    have h1 := zero_shift_iff hw (by omega) (show 0<i by omega) he (selected_greedy M)
    have h2 := unit_shift_iff hw (by omega) (by omega) (show 0<i by omega) he (selected_greedy (M+1))
    grind
  · intro s hs hh
    have h := left_mass (a:=A+2) (z:=z) hw (by omega) hs hh (by unfold Y; omega)
    rw [← Nat.add_assoc H A 2] at h
    have ht := window_mono (P:=Rough (M-s)) (Q:=Rough (M-s)) (a:=A+2) (u:=A)
      (b:=Y-s+1) (v:=Y-s+1) (by omega) (fun _ _ _ _ h => ⟨by omega,h⟩)
    have hd := left_drop (A:=A) hw hm hband hs hh
    grind
  · intro s hs hh
    let P := fun d => selected (M+s) d ∧ ¬ Rough (M+s) d
    have h := right_mass (a:=A+2) (z:=z) hw (by omega) hs hh (by unfold Y; omega)
      (selected_greedy (M+s))
    rw [← Nat.add_assoc H A 2] at h
    have ht := window_mono (P:=P) (Q:=P) (a:=A+2) (u:=A)
      (b:=Y+1) (v:=Y+1) (by omega) (fun _ _ _ _ h => ⟨by omega,h⟩)
    have hx := window_mono (P:=P) (Q:=P) (a:=A) (u:=1)
      (b:=Y+1) (v:=M+s) (by omega) (fun _ hi _ _ h => ⟨hi,h⟩)
    have he := split_cost (selected_greedy (M+s)) 1
    rw [whole] at he
    change _ ≤ 2 * window (A+2) (Y+1) P at h
    change _ = roughSum (M+s) + window 1 (M+s) P at he
    change _ ≤ window A (Y+1) P ∧ _
    grind
  · intro s _ _ d hd hu hr
    obtain ⟨p,hp,hpd,hpm⟩ := positive_shift_no_rough hw (by omega) hd hu
    have := hr.2 p hp hpm
    omega

/-- The entire correction that forward transport leaves unpaid. -/
noncomputable def correction (n h : Nat) :=
  greedyCost (h+1) (selected (n+h)) + proper (n+h) (selected (n+h)) (h+1)

noncomputable def cost (n : Nat) := greedyCost n (selected n)

theorem sandwich {n : Nat} (hn : 0<n) (h : Nat) :
    correction n h ≤ cost (n+h) ∧ cost (n+h) ≤ cost n + correction n h := by
  have hg := selected_greedy (n+h)
  have hu := propagate (selected_greedy n) hg hn
  have hl := separate (a:=1) (b:=h+1) (c:=h+1) (d:=n+h) (P:=selected (n+h))
    (Q:=fun d => selected (n+h) d ∧ ¬ Rough (n+h) d) (R:=selected (n+h))
    (by omega) (by omega) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h.1)
  rw [whole,whole (S:=selected (n+h)) (n:=n+h)] at hl
  unfold correction cost proper at *
  grind

/-- No loss of quantifiers when checking a chosen family of shifts. -/
theorem bounded_family_iff (F : Nat → Nat → Prop) (D : Rat)
    (parents : ∀ n h, F n h → 0<n ∧ cost n ≤ D) :
    (∃ C : Rat, ∀ n h, F n h → cost (n+h) ≤ C) ↔
      ∃ C : Rat, ∀ n h, F n h → correction n h ≤ C := by
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C,fun n h hf => Rat.le_trans (sandwich (parents n h hf).1 h).1 (hC n h hf)⟩
  · rintro ⟨C,hC⟩
    refine ⟨D+C,fun n h hf => ?_⟩
    obtain ⟨hn,hd⟩ := parents n h hf
    have := (sandwich hn h).2
    have := hC n h hf
    grind

theorem left_full {M Y H A s : Nat} {C : Rat} (hb : Barrier M Y H A C)
    (hs : 0<s) (hh : s≤H) : C + roughSum M ≤ cost (M-s) := by
  have hl := (hb.left s hs hh).2
  have hr := split_cost (selected_greedy (M-s)) 1
  rw [whole] at hr
  have nn : 0 ≤ proper (M-s) (selected (M-s)) 1 := window_nn ..
  unfold cost roughSum at *
  grind

theorem right_full {M Y H A s : Nat} {C : Rat} (hb : Barrier M Y H A C)
    (hs : 2≤s) (hh : s≤H) :
    C ≤ proper (M+s) (selected (M+s)) A ∧ C ≤ cost (M+s) := by
  have hl := hb.right s hs hh
  have hm := hb.large
  have nn : 0 ≤ roughSum (M+s) := window_nn ..
  refine ⟨Rat.le_trans hl.1 (window_mono (by omega) (fun _ _ h _ hp => ⟨h,hp⟩)),?_⟩
  unfold cost
  grind

theorem nearby (H A C : Nat) :
    ∃ Y L, 0 < L ∧ ∀ n, L ≤ n →
      ∃ M, n < M ∧ M ≤ n+L ∧ Barrier M Y H A C := by
  obtain ⟨Y,hY⟩ := barrier H A C
  obtain ⟨hp,hw,_⟩ := wheel_spec Y
  refine ⟨Y,wheel Y+Y+H,by omega,fun n hn => ?_⟩
  let M := n-n%wheel Y+wheel Y
  have hmod := Nat.mod_lt n hp
  have hlo : n<M := by unfold M; omega
  have hd : wheel Y ∣ M := Nat.dvd_add (Nat.dvd_sub_mod _) (Nat.dvd_refl _)
  exact ⟨M,hlo,by unfold M; omega,hY M (by omega)
    (fun p h h' => Nat.dvd_trans (hw p h h') hd)⟩

/-- Uniform holes for full bounded-cost amplification. Every sufficiently
late interval of a fixed length contains H consecutive endpoints above C
on either side of the parent. The right-side block already pays from
proper marks at offsets at least A. -/
theorem holes (H A C : Nat) :
    ∃ L, ∀ n, 2*L ≤ n →
      (∃ b, n < b ∧ b+H ≤ n+L ∧ ∀ i, i<H →
        (C:Rat) < cost (b+i) ∧ (C:Rat) < proper (b+i) (selected (b+i)) A) ∧
      (∃ b, n-L ≤ b ∧ b+H ≤ n ∧ ∀ i, i<H → (C:Rat) < cost (b+i)) := by
  obtain ⟨Y,L,hp,h⟩ := nearby (H+2) A (C+1)
  have hlt := Rat.natCast_lt_natCast.mpr (show C<C+1 by omega)
  refine ⟨L+H+2,fun n hn => ?_⟩
  obtain ⟨M,h1,h2,hb⟩ := h n (by omega)
  obtain ⟨R,h3,h4,hr⟩ := h (n-(L+2)) (by omega)
  constructor
  · refine ⟨M+2,by omega,by omega,fun i hi => ?_⟩
    rw [Nat.add_assoc]
    have ht := right_full hb (s:=2+i) (by omega) (by omega)
    grind
  · refine ⟨R-H,by omega,by omega,fun i hi => ?_⟩
    have ht := left_full hr (s:=H-i) (by omega) (by omega)
    rw [show R-H+i=R-(H-i) by omega]
    have nn : 0 ≤ roughSum R := window_nn ..
    grind

/-- On the right of the quiet pair every shift in a prescribed finite
range defeats a constant correction, even after any fixed offset cutoff. -/
theorem no_uniform_repair (H A C N : Nat) :
    ∃ M Y, N < M ∧ H+A < Y ∧ Y < M ∧
      (∀ i, 2 < i → i ≤ Y → ¬ selected M i ∧ ¬ selected (M+1) i) ∧
      (∀ h, 1 ≤ h → h ≤ H →
        (C:Rat) < proper (M+1+h) (selected (M+1+h)) (A+H+1) ∧
        (C:Rat) < correction (M+1) h ∧
        roughSum M + (C:Rat) < roughSum (M-h)) := by
  obtain ⟨Y,L,hL,ht⟩ := nearby (H+1) (A+H+1) (C+1)
  obtain ⟨M,h1,_,hb⟩ := ht (N+L) (by omega)
  have := hb.band
  have := hb.large
  refine ⟨M,Y,by omega,by omega,by omega,hb.quiet,fun h hh hH => ?_⟩
  have hx := (right_full hb (s:=1+h) (by omega) (by omega)).1
  rw [← Nat.add_assoc M 1 h] at hx
  have hl := (hb.left h hh (by omega)).2
  have hlt := Rat.natCast_lt_natCast.mpr (show C<C+1 by omega)
  have he : proper (M+1+h) (selected (M+1+h)) (A+H+1) ≤
      proper (M+1+h) (selected (M+1+h)) (h+1) :=
    window_mono (by omega) (fun _ _ _ _ h => ⟨by omega,h⟩)
  have hn : 0 ≤ greedyCost (h+1) (selected (M+1+h)) := by
    rw [← whole]
    exact window_nn ..
  unfold correction
  grind

/-- Count shifts j in [0,H) starting at shift b. -/
noncomputable def countBelow (H : Nat) (f : Nat → Rat) (u : Rat) :=
  total H (fun j => if f j ≤ u then 1 else 0)

theorem count_mono {H : Nat} {f g : Nat → Rat} {u v : Rat}
    (h : ∀ j, j < H → f j ≤ u → g j ≤ v) :
    countBelow H f u ≤ countBelow H g v := by
  apply mono
  intro j hj
  have := h j hj
  grind

/-- The parent hypothesis is needed only for the lower count. -/
theorem count_sandwich {n : Nat} (hn : 0<n) (b H : Nat) (u : Rat) :
    countBelow H (fun j => correction n (b+j)) u ≤
      countBelow H (fun j => cost (n+(b+j))) (cost n + u) ∧
    countBelow H (fun j => cost (n+(b+j))) u ≤
      countBelow H (fun j => correction n (b+j)) u := by
  constructor
  · apply count_mono
    intro j _ hj
    have := (sandwich hn (b+j)).2
    grind
  · apply count_mono
    intro j _ hj
    exact Rat.le_trans (sandwich hn (b+j)).1 hj

/-- All shifts paying little correction must already have a quiet
rough window among the new marks. No parental bound enters. -/
theorem prefix_ceiling {n b B : Nat} (hn : 0<n) (hb : B ≤ b) (A H : Nat) (u : Rat) :
    countBelow H (fun j => correction n (b+j)) u ≤
      countBelow H (fun j => mass A B (n+(b+j))) u := by
  apply count_mono
  intro j _ hj
  let t := n+(b+j)
  have ht : B < t := by unfold t; omega
  have hm : mass A B t ≤ greedyCost (b+j+1) (selected t) := by
    rw [← whole]
    exact window_mono (P:=Rough t) (a:=A) (b:=B+1) (by omega)
      (fun _ hi _ _ hr => ⟨hi,forced (selected_greedy t) hr⟩)
  have hp : 0 ≤ proper t (selected t) (b+j+1) := window_nn ..
  change greedyCost (b+j+1) (selected t) + proper t (selected t) (b+j+1) ≤ u at hj
  change mass A B t ≤ u
  grind

end Erdos460.Packed.Amplify
#print axioms Erdos460.Packed.Amplify.cut
#print axioms Erdos460.Packed.Amplify.constant
#print axioms Erdos460.Packed.Amplify.inject
#print axioms Erdos460.Packed.Amplify.wheel_spec
#print axioms Erdos460.Packed.Amplify.harmonic_stride
#print axioms Erdos460.Packed.Amplify.free_large
#print axioms Erdos460.Packed.Amplify.prime_nonneg
#print axioms Erdos460.Packed.Amplify.next_block
#print axioms Erdos460.Packed.Amplify.supply
#print axioms Erdos460.Packed.Amplify.bill_nn
#print axioms Erdos460.Packed.Amplify.window_mono
#print axioms Erdos460.Packed.Amplify.split_cost
#print axioms Erdos460.Packed.Amplify.transport
#print axioms Erdos460.Packed.Amplify.whole
#print axioms Erdos460.Packed.Amplify.window_nn
#print axioms Erdos460.Packed.Amplify.propagate
#print axioms Erdos460.Packed.Amplify.right_mass
#print axioms Erdos460.Packed.Amplify.left_mass
#print axioms Erdos460.Packed.Amplify.separate
#print axioms Erdos460.Packed.Amplify.left_drop
#print axioms Erdos460.Packed.Amplify.barrier
#print axioms Erdos460.Packed.Amplify.sandwich
#print axioms Erdos460.Packed.Amplify.bounded_family_iff
#print axioms Erdos460.Packed.Amplify.left_full
#print axioms Erdos460.Packed.Amplify.right_full
#print axioms Erdos460.Packed.Amplify.nearby
#print axioms Erdos460.Packed.Amplify.holes
#print axioms Erdos460.Packed.Amplify.no_uniform_repair
#print axioms Erdos460.Packed.Amplify.count_mono
#print axioms Erdos460.Packed.Amplify.count_sandwich
#print axioms Erdos460.Packed.Amplify.prefix_ceiling
