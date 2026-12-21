import JointCharge

namespace Erdos460.Saturation
open Erdos460.HarmonicReuse

/-- The composite branch, above the square of the least divisor. -/
def Charged (n P a : Nat) : Prop :=
  ∃ p, P ≤ p ∧ Hit n p a ∧ p*p ≤ a ∧ p*(p+1) ≤ n-a

/-- No divisor in the excluded range. -/
def Free (P t : Nat) : Prop := ∀ d, 1 < d → d < P → ¬ d ∣ t

private theorem multiple (B : Nat) :
    ∃ m : Nat, 0 < m ∧ ∀ d, 0 < d → d ≤ B → d ∣ m := by
  induction B with
  | zero => exact ⟨1,by decide,by intros; omega⟩
  | succ B ih =>
    obtain ⟨m,hm,h⟩ := ih
    refine ⟨m*(B+1),Nat.mul_pos hm (by omega),?_⟩
    intro d hd db
    by_cases e : d = B+1
    · subst d; exact Nat.dvd_mul_left _ _
    exact Nat.dvd_mul_right_of_dvd (h d hd (by omega)) _

private theorem least (t : Nat) (ht : 1 < t) :
    ∃ p, 1 < p ∧ p ∣ t ∧ ∀ d, 1 < d → d ∣ t → p ≤ d := by
  -- Search down a bounded list of candidates while keeping divisibility of t.
  suffices aux : ∀ b, 1 < b → b ∣ t →
      ∃ p, 1 < p ∧ p ∣ t ∧ ∀ d, 1 < d → d ∣ t → p ≤ d from aux t ht (Nat.dvd_refl _)
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb bt
    by_cases ok : ∀ d, 1 < d → d ∣ t → b ≤ d
    · exact ⟨b,hb,bt,ok⟩
    apply Classical.byContradiction
    intro no
    exact ok fun d hd dt => Nat.le_of_not_lt fun lt => no (ih d lt hd dt)

/-- A single late endpoint realizes the complete small-divisor pattern
on [L,L+w]. The width w may grow with L. -/
theorem realize {P L w z : Nat} (K : Nat) (hz : w+2 ≤ z) (big : z*z ≤ L) :
    ∃ n, K < n ∧ L+w < n ∧ ∀ i ≤ w,
      (Charged n P (L+i) ↔ Free P (z-i)) := by
  obtain ⟨m,hm,all⟩ := multiple z
  let T := m*(K+z*(z+1)+1)
  have wide : K+z*(z+1)+1 ≤ T := by
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hm)
  refine ⟨L+z+T,by omega,by omega,?_⟩
  intro i hi
  have lo : 1 < z-i := by omega
  have high : z-i ≤ z := by omega
  have shift : L+z+T-(L+i) = z-i+T := by omega
  have same (d : Nat) (hd : 1 < d) (le : d ≤ z) : d ∣ z-i ↔ d ∣ z-i+T :=
    Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd (all d (by omega) le) _)
  constructor
  · rintro ⟨p,hp,h,_,_⟩ d hd lt dvd
    have dz := Nat.le_of_dvd (by omega : 0 < z-i) dvd
    have := h.2.2.2.2 d hd (by rw [shift]; exact (same d hd (by omega)).mp dvd)
    omega
  · intro free
    obtain ⟨p,hp,dvd,minimal⟩ := least (z-i) lo
    have pz := Nat.le_trans (Nat.le_of_dvd (by omega : 0 < z-i) dvd) high
    have lower := Nat.le_of_not_lt fun lt => free p hp lt dvd
    have sq := Nat.mul_le_mul pz pz
    have cut : p*(p+1) ≤ z*(z+1) := Nat.mul_le_mul pz (Nat.succ_le_succ pz)
    have pa := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < p) (by omega : 0 < p))
      (Nat.dvd_mul_right p p)
    refine ⟨p,lower,⟨by omega,by omega,hp,by rw [shift]; exact (same p hp pz).mp dvd,?_⟩,
      by omega,by omega⟩
    intro d hd div
    by_cases ge : p ≤ d
    · exact ge
    rw [shift] at div
    exact minimal d hd ((same d hd (by omega)).mpr div)

/-- Every sufficiently far window can be replayed with every eligible
position charged, preserving the endpoint's entire small-divisor pattern. -/
theorem dominate {P L w M n : Nat} (K : Nat) (period : 0 < M)
    (covers : ∀ d, 1 < d → d < P → d ∣ M)
    (big : (w+1+M)*(w+1+M) ≤ L) (endpt : L+w+2 ≤ n) :
    ∃ N, K < N ∧ L+w < N ∧ ∀ i ≤ w,
      (Charged N P (L+i) ↔ Free P (n-(L+i))) := by
  let t := n-(L+w+2)
  let z := w+2+t%M
  have zm : z ≤ w+1+M := by have := Nat.mod_lt t period; unfold z; omega
  obtain ⟨N,late,wide,h⟩ := realize (P := P) (L := L) (w := w) (z := z)
    K (by unfold z; omega) (Nat.le_trans (Nat.mul_le_mul zm zm) big)
  refine ⟨N,late,wide,?_⟩
  intro i hi
  rw [h i hi]
  have shift : n-(L+i) = z-i+M*(t/M) := by
    have eq := Nat.mod_add_div t M
    simp only [z,t] at eq ⊢
    omega
  rw [shift]
  have eq (d : Nat) (hd : 1 < d) (lt : d < P) : d ∣ z-i ↔ d ∣ z-i+M*(t/M) :=
    Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd (covers d hd lt) _)
  exact ⟨fun a d hd lt dvd => a d hd lt ((eq d hd lt).mpr dvd),
    fun a d hd lt dvd => a d hd lt ((eq d hd lt).mp dvd)⟩

/-- At threshold five the joint envelope of #318 is attained on
arbitrarily long blocks, by composite translates above the square cutoff. -/
theorem sharp_six {L k : Nat} (K : Nat) (big : (6*k+7)*(6*k+7) ≤ L) :
    ∃ n, K < n ∧ L+6*k < n ∧ ∀ i ≤ 6*k,
      (Charged n 5 (L+i) ↔ i%6 = 0 ∨ i%6 = 2) := by
  obtain ⟨n,late,wide,h⟩ := realize (P := 5) (L := L) (w := 6*k) (z := 6*k+7)
    K (by omega) big
  refine ⟨n,late,wide,?_⟩
  intro i hi
  rw [h i hi]
  constructor
  · intro free
    have := free 2 (by decide) (by decide)
    have := free 3 (by decide) (by decide)
    omega
  · intro r d hd lt
    have cases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases cases with rfl|rfl|rfl <;> omega

#print axioms realize
#print axioms dominate
#print axioms sharp_six
private theorem pattern (L k : Nat) :
    (slots 1 L k).length = k ∧ (slots 1 L k).Pairwise (· < ·) ∧
    ∀ a ∈ slots 1 L k, L ≤ a ∧ a ≤ L+6*k ∧ ((a-L)%6 = 0 ∨ (a-L)%6 = 2) := by
  match k with
  | 0 => simp [slots]
  | 1 => simp [slots]
  | k+2 =>
    obtain ⟨len,inc,h⟩ := pattern (L+6) k
    change (L :: (L+2) :: slots 1 (L+6) k).length = _ ∧
      (L :: (L+2) :: slots 1 (L+6) k).Pairwise _ ∧
      ∀ a ∈ L :: (L+2) :: slots 1 (L+6) k, _
    refine ⟨by simp [len],List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,inc⟩⟩,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · omega
      · have := h a ha; omega
    · intro a ha
      have := h a ha
      omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · omega
      rcases List.mem_cons.mp ha with rfl|ha
      · omega
      have := h a ha
      omega

/-- The harmonic upper bound is the maximum over every allowed
endpoint and increasing list of fixed length. Late endpoints attain it. -/
theorem exact_max {L k : Nat} (K : Nat) (big : (6*k+7)*(6*k+7) ≤ L) :
    (∀ n (xs : List Nat), xs.length = k → xs.Pairwise (· < ·) →
      (∀ a ∈ xs, L ≤ a ∧ Charged n 5 a) → mass xs ≤ mass (slots 1 L k)) ∧
    ∃ (n : Nat) (xs : List Nat), K < n ∧ xs.length = k ∧ xs.Pairwise (· < ·) ∧
      (∀ a ∈ xs, L ≤ a ∧ Charged n 5 a) ∧ mass xs = mass (slots 1 L k) := by
  constructor
  · intro n xs len inc ok
    rw [← len]
    have pos : 0 < (6*k+7)*(6*k+7) := Nat.mul_pos (by omega) (by omega)
    apply Erdos460.JointCharge.joint_cap (n := n) (by omega) xs inc
    intro a ha
    obtain ⟨al,p,hp,hit,_⟩ := ok a ha
    exact ⟨al,p,hp,hit⟩
  · obtain ⟨n,late,_,h⟩ := sharp_six K big
    obtain ⟨len,inc,s⟩ := pattern L k
    refine ⟨n,slots 1 L k,late,len,inc,?_,rfl⟩
    intro a ha
    obtain ⟨al,high,r⟩ := s a ha
    have hit := (h (a-L) (by omega)).mpr r
    rw [Nat.add_sub_of_le al] at hit
    exact ⟨al,hit⟩

#print axioms exact_max
end Erdos460.Saturation
