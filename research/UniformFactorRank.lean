import RoughFactorRank

namespace Erdos460.Acquisition.FactorRank.Uniform
open Erdos460.Acquisition
open Erdos460.Acquisition.FactorRank

def HasRank (m r : Nat) : Prop :=
  ∃ ps : List Nat, ps.length=r ∧ ps.prod=m ∧ ∀ p ∈ ps, Prime p

theorem hasRank_exists (m : Nat) (hm : 0<m) : ∃ r, HasRank m r := by
  obtain ⟨ps,hprod,hprime⟩ := factorization_exists m hm
  exact ⟨ps.length,ps,rfl,hprod,hprime⟩

theorem minRank_exists (m : Nat) (hm : 0<m) :
    ∃ r, HasRank m r ∧ ∀ s, s<r → ¬ HasRank m s := by
  obtain ⟨a,ha⟩ := hasRank_exists m hm
  obtain ⟨r,_,hr,hmin⟩ := minimal_of_witness (HasRank m) a ha
  exact ⟨r,hr,hmin⟩

noncomputable def rank (m : Nat) : Nat :=
  open Classical in
  if hm : 0<m then Classical.choose (minRank_exists m hm) else 0

theorem rank_spec {m : Nat} (hm : 0<m) :
    HasRank m (rank m) ∧ ∀ s, s<rank m → ¬ HasRank m s := by
  classical
  unfold rank
  split
  · exact Classical.choose_spec (minRank_exists m hm)
  · omega

theorem rank_iff {m K : Nat} (hm : 0<m) :
    LowRank K m ↔ rank m ≤ K := by
  have hs := rank_spec hm
  constructor
  · rintro ⟨ps,hk,hprod,hp⟩
    by_cases h : rank m ≤ K
    · exact h
    · exact False.elim (hs.2 ps.length (by omega) ⟨ps,rfl,hprod,hp⟩)
  · intro h
    obtain ⟨ps,hlen,hprod,hp⟩ := hs.1
    exact ⟨ps,by omega,hprod,hp⟩

theorem pow_two_ge_succ (r : Nat) : r+1 ≤ 2^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ]
    omega

theorem rank_le_mark {m : Nat} (hm : 0<m) : rank m ≤ m := by
  obtain ⟨ps,hlen,hprod,hp⟩ := (rank_spec hm).1
  have hr : Rough ps.prod 1 := fun p hq _ => hq.1
  have hh := rough_rank_height ps 1 hp hr
  have hh' : 2^(rank m) ≤ m := by simpa only [hlen,hprod] using hh
  have h := pow_two_ge_succ (rank m)
  omega

/-- Finite Bernoulli inequality, in integer-scaled form. -/
theorem bernoulli_nat (a r : Nat) :
    (a+1)*(a+1)^r ≤ (a+1)*a^r + r*(a+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : a^r ≤ (a+1)^r := Nat.pow_le_pow_left (by omega) _
    calc
      (a+1)*(a+1)^(r+1) = ((a+1)*(a+1)^r)*(a+1) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ ((a+1)*a^r+r*(a+1)^r)*(a+1) := Nat.mul_le_mul_right _ ih
      _ = ((a+1)*a^r)*(a+1)+(r*(a+1)^r)*(a+1) := Nat.add_mul ..
      _ = (a+1)*a^(r+1)+(a+1)*a^r+r*(a+1)^(r+1) := by
        rw [Nat.pow_succ a, Nat.pow_succ (a+1), ← Nat.mul_assoc r]
        rw [← Nat.mul_assoc (a+1), Nat.mul_add, Nat.mul_one]
      _ ≤ (a+1)*a^(r+1)+(a+1)*(a+1)^r+r*(a+1)^(r+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hpow) _) _
      _ = (a+1)*a^(r+1)+(r+1)*(a+1)^(r+1) := by
        rw [Nat.add_mul (r) 1, Nat.one_mul]
        rw [show (a+1)*(a+1)^r = (a+1)^(r+1) by rw [Nat.pow_succ,Nat.mul_comm]]
        omega

/-- If the discount denominator is at least twice the rank,
the discounted weight retains at least half the unweighted weight. -/
theorem half_power (a r : Nat) (h : 2*r ≤ a+1) :
    (a+1)^r ≤ 2*a^r := by
  have hb := bernoulli_nat a r
  have hmul := Nat.mul_le_mul_right ((a+1)^r) h
  have he : (a+1)*(a+1)^r ≤ 2*((a+1)*a^r) := by
    rw [Nat.mul_assoc] at hmul
    omega
  rw [← Nat.mul_assoc, Nat.mul_comm 2 (a+1),Nat.mul_assoc] at he
  exact Nat.le_of_mul_le_mul_left he (by omega)

def discount (a R r : Nat) : Nat := a^r*(a+1)^(R-r)

theorem half_discount (a R r : Nat) (hr : r≤R) (h : 2*r≤a+1) :
    (a+1)^R ≤ 2*discount a R r := by
  have hh := Nat.mul_le_mul_right ((a+1)^(R-r)) (half_power a r h)
  rw [← Nat.pow_add,show r+(R-r)=R by omega,Nat.mul_assoc] at hh
  exact hh

theorem psum_mul (c : Nat) (f : Nat → Nat) (N : Nat) :
    psum (fun i => c*f i) N = c*psum f N := by
  induction N with
  | zero => simp [psum]
  | succ n ih => rw [psum,ih,psum,Nat.mul_add]

noncomputable def tiltedHit (a R : Nat) (w : Nat → Nat) (m d : Nat) : Nat :=
  open Classical in
  if Rough m d then discount a R (rank m)*w d else 0

theorem rank_hit_le_tilted {m d K R : Nat} (hm : 0<m) (hR : K≤R)
    (w : Nat → Nat) :
    (2*K+2)^R * rankHit K w m d ≤
      2*tiltedHit (2*K+1) R w m d := by
  classical
  unfold rankHit tiltedHit
  by_cases h : LowRank K m ∧ Rough m d
  · rw [ite_eq_left h,ite_eq_left h.2]
    have hr := (rank_iff hm).mp h.1
    have hh := half_discount (2*K+1) R (rank m) (by omega) (by omega)
    have hh' := Nat.mul_le_mul_right (w d) hh
    rw [Nat.mul_assoc] at hh'
    exact hh'
  · rw [ite_eq_right h,Nat.mul_zero]
    exact Nat.zero_le _

noncomputable def tiltedEndpoint (a R : Nat) (w : Nat → Nat) (n : Nat) : Nat :=
  psum (fun j => tiltedHit a R w (n-(j+1)) (j+1)) (n-1)

theorem rank_endpoint_le_tilted (K R n : Nat) (hR : K≤R)
    (w : Nat → Nat) :
    (2*K+2)^R * rankEndpoint K w n ≤
      2*tiltedEndpoint (2*K+1) R w n := by
  unfold rankEndpoint tiltedEndpoint
  rw [← psum_mul,← psum_mul]
  apply psum_mono
  intro j hj
  exact rank_hit_le_tilted (by omega) hR w

/-- All endpoint weights in a prefix retain the same positive scale. -/
theorem rank_prefix_le_tilted (K R N : Nat) (hR : K≤R)
    (w : Nat → Nat) :
    (2*K+2)^R * psum (fun t => rankEndpoint K w (t+2)) N ≤
      2*psum (fun t => tiltedEndpoint (2*K+1) R w (t+2)) N := by
  rw [← psum_mul,← psum_mul]
  apply psum_mono
  intro t _
  exact rank_endpoint_le_tilted K R (t+2) hR w

theorem tilted_transpose (a R N : Nat) (w : Nat → Nat) :
    psum (fun t => tiltedEndpoint a R w (t+2)) N =
      psum (fun i => psum (fun j => tiltedHit a R w (i+1) (j+1)) (N-i)) N := by
  have he : psum (fun t => tiltedEndpoint a R w (t+2)) N =
      psum (fun t => psum (fun j => tiltedHit a R w ((t-j)+1) (j+1)) (t+1)) N := by
    apply psum_congr
    intro t ht
    unfold tiltedEndpoint
    rw [show t+2-1=t+1 by omega]
    apply psum_congr
    intro j hj
    rw [show t+2-(j+1)=t-j+1 by omega]
  rw [he,triangle (fun i j => tiltedHit a R w (i+1) (j+1)) N]

#print axioms rank_iff
#print axioms rank_le_mark
#print axioms bernoulli_nat
#print axioms half_power
#print axioms half_discount
#print axioms rank_hit_le_tilted
#print axioms rank_prefix_le_tilted
#print axioms tilted_transpose

theorem tilted_mark_exact {m : Nat} (hm : 1<m) (a R : Nat)
    (w : Nat → Nat) (N : Nat) :
    psum (fun j => tiltedHit a R w m (j+1)) N =
      discount a R (rank m)*psum (fun j => w (j+1)) (min N (least m-1)) := by
  classical
  rw [← psum_mul, ← psum_trunc (fun j => discount a R (rank m)*w (j+1)) N (least m-1)]
  apply psum_congr
  intro j _
  unfold tiltedHit
  rw [rough_iff_lt_least (least_spec hm)]
  by_cases hj : j<least m-1
  · rw [ite_eq_left hj,ite_eq_left (by omega : j+1<least m)]
  · rw [ite_eq_right hj,ite_eq_right (by omega : ¬ j+1<least m)]

theorem rank_unit : rank 1 = 0 := by
  have h := (rank_iff (by decide : 0<1)).mp
    (show LowRank 0 1 from ⟨[],by simp,by simp,by simp⟩)
  omega

theorem tilted_unit_exact (a R : Nat) (w : Nat → Nat) (N : Nat) :
    psum (fun j => tiltedHit a R w 1 (j+1)) N =
      (a+1)^R*psum (fun j => w (j+1)) N := by
  rw [← psum_mul]
  apply psum_congr
  intro j _
  have hr : Rough 1 (j+1) := by
    intro p hp hd
    rw [Nat.dvd_one] at hd
    have := hp.1
    omega
  unfold tiltedHit
  rw [ite_eq_left hr,rank_unit]
  simp [discount]

noncomputable def tiltedBudget (a R : Nat) (w : Nat → Nat) (m : Nat) : Nat :=
  discount a R (rank m)*psum (fun j => w (j+1)) (least m-1)

/-- Uniform tilted prefix mean is bounded by a moment on the translated
marks, with an explicit separate unit correction. -/
theorem tilted_mean_budget (a R N : Nat) (w : Nat → Nat) :
    psum (fun t => tiltedEndpoint a R w (t+2)) N ≤
      (a+1)^R*psum (fun j => w (j+1)) N +
      psum (fun i => tiltedBudget a R w (i+2)) (N-1) := by
  cases N with
  | zero => simp [psum]
  | succ n =>
    rw [tilted_transpose,psum_shift]
    simp only [Nat.zero_add,Nat.sub_zero,Nat.add_sub_cancel]
    rw [tilted_unit_exact]
    apply Nat.add_le_add_left
    apply psum_mono
    intro i hi
    rw [tilted_mark_exact (by omega : 1<i+1+1)]
    unfold tiltedBudget
    exact Nat.mul_le_mul_left _ (psum_le_of_le _ (Nat.min_le_right _ _))

/-- Exact finite generating-function transfer. The analytical bound
on the last moment is deliberately not asserted as a Lean theorem. -/
theorem uniform_rank_transfer (K R N : Nat) (hR : K≤R) (w : Nat → Nat) :
    (2*K+2)^R * psum (fun t => rankEndpoint K w (t+2)) N ≤
      2*((2*K+2)^R*psum (fun j => w (j+1)) N +
      psum (fun i => tiltedBudget (2*K+1) R w (i+2)) (N-1)) := by
  exact Nat.le_trans (rank_prefix_le_tilted K R N hR w)
    (Nat.mul_le_mul_left 2 (tilted_mean_budget (2*K+1) R N w))

#print axioms tilted_mark_exact
#print axioms tilted_unit_exact
#print axioms tilted_mean_budget
#print axioms uniform_rank_transfer

end Erdos460.Acquisition.FactorRank.Uniform
