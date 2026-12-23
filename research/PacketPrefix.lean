/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import research.PacketExists

open Finset
namespace Erdos460.ActualPacketDelay
open Erdos460.Acquisition

def SmoothOn (P : Finset ℕ) (m : ℕ) : Prop :=
  ∀ q, Nat.Prime q → q∣m → q∈P

theorem selected_smooth {P : Finset ℕ} {n B a : ℕ} (hn : B<n) (hn1 : 1<n)
    (ha : 1<a) (haB : a≤B)
    (hother : ∀ q, Nat.Prime q → q≤B → q∉P → n ≡ 1 [MOD q])
    (hs : selected n a) : SmoothOn P (a-1) := by
  intro q hq hd
  by_contra h
  have hql : q≤a-1 := Nat.le_of_dvd (by omega) hd
  have hn1div : q∣n-1 := Nat.modEq_zero_iff_dvd.mp
    ((hother q hq (by omega) h).sub (by omega) (by omega) (Nat.ModEq.refl 1))
  have hdiv : q∣n-a := by
    have hh := Nat.dvd_sub hn1div hd
    rwa [show n-1-(a-1)=n-a by omega] at hh
  exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt hdiv hn1div
    (greedy_pairwise (selected_greedy n) hs (one_selected hn1) (by omega))

theorem smooth_superrough {P : Finset ℕ} (hP : Packet P)
    {n B a : ℕ} (hn : B<n) (ha : 1<a) (haB : a≤B)
    (hmod : ∀ p∈P, n ≡ 3 [MOD p])
    (hother : ∀ q, Nat.Prime q → q≤B → q∉P → n ≡ 1 [MOD q])
    (hs : SmoothOn P (a-1)) :
    ∀ q, Nat.Prime q → q∣n-a → B<q := by
  intro q hq hd
  by_contra! hqB
  have hx : n ≡ a [MOD q] := by
    have hh := (Nat.modEq_zero_iff_dvd.mpr hd).add (Nat.ModEq.refl a)
    simpa [Nat.sub_add_cancel (show a≤n by omega)] using hh
  by_cases hm : q∈P
  · obtain ⟨r,hr,hrP,hrd⟩ := outside_factor hP hm (hx.symm.trans (hmod q hm))
    exact hrP (hs r hr hrd)
  · have hh := hx.symm.trans (hother q hq hqB hm)
    have hqd : q∣a-1 := Nat.modEq_zero_iff_dvd.mp
      (hh.sub (by omega) (by omega) (Nat.ModEq.refl 1))
    exact hm (hs q hq hqd)

theorem mathlibPrime {p : ℕ} (hp : Acquisition.Prime p) : Nat.Prime p := by
  rw [Nat.prime_def_lt]
  refine ⟨hp.1,?_⟩
  intro m hm hd
  rcases hp.2 m hd with h|h
  · exact h
  · omega

theorem superrough_selected {n B a : ℕ} (hn : B<n) (ha : a≤B)
    (h : ∀ q, Nat.Prime q → q∣n-a → B<q) : selected n a := by
  apply (selected_greedy n a).mpr
  refine ⟨by omega,?_⟩
  intro b hb _
  apply (coprime_iff_no_common_prime (by omega : 0<n-a)).mpr
  intro p hp hpa hpb
  have hpd := Nat.dvd_sub hpb hpa
  have he : n-b-(n-a)=a-b := by omega
  rw [he] at hpd
  have hle := Nat.le_of_dvd (by omega : 0<a-b) hpd
  have hgt := h p (mathlibPrime hp) hpa
  omega

/-- All accepted offsets after one are exactly shifted smooth numbers.
Every such translate has no prime factor at or below the full cutoff. -/
theorem exact_packet_prefix {P : Finset ℕ} (hP : Packet P)
    {n B : ℕ} (hn : B<n) (hn1 : 1<n)
    (hmod : ∀ p∈P, n ≡ 3 [MOD p])
    (hother : ∀ q, Nat.Prime q → q≤B → q∉P → n ≡ 1 [MOD q]) :
    ∀ a, 1<a → a≤B →
      (selected n a ↔ SmoothOn P (a-1)) ∧
      (selected n a → ∀ q, Nat.Prime q → q∣n-a → B<q) := by
  intro a ha haB
  have hp : selected n a → SmoothOn P (a-1) :=
    selected_smooth hn hn1 ha haB hother
  have hr : SmoothOn P (a-1) → ∀ q, Nat.Prime q → q∣n-a → B<q :=
    smooth_superrough hP hn ha haB hmod hother
  exact ⟨⟨hp,fun hs => superrough_selected hn haB (hr hs)⟩,fun hs => hr (hp hs)⟩

theorem exists_exact_packet_prefix (P : Finset ℕ) (hP : Packet P) (B : ℕ) :
    ∃ n, B<n ∧ 1<n ∧ selected n 1 ∧
      ∀ a, 1<a → a≤B →
        (selected n a ↔ SmoothOn P (a-1)) ∧
        (selected n a → ∀ q, Nat.Prime q → q∣n-a → B<q) := by
  obtain ⟨n,hn,hn1,hmod,hother⟩ := packet_endpoint P hP B
  exact ⟨n,hn,hn1,one_selected hn1,exact_packet_prefix hP hn hn1 (fun p hp => (hmod p hp).2) hother⟩

noncomputable def smoothBox (P : Finset ℕ) (B : ℕ) : Finset ℕ :=
  open Classical in (Icc 1 (B-1)).filter (SmoothOn P)

noncomputable def prefixWeight (n B : ℕ) : ℝ :=
  open Classical in ∑ a ∈ (Icc 1 B).filter (selected n), (1:ℝ)/a

theorem exact_prefix_weight {P : Finset ℕ} {n B : ℕ}
    (hB : 1≤B) (h1 : selected n 1)
    (hp : ∀ a, 1<a → a≤B → (selected n a ↔ SmoothOn P (a-1))) :
    prefixWeight n B = 1+∑ m∈smoothBox P B, (1:ℝ)/(m+1:ℕ) := by
  classical
  have he : (Icc 1 B).filter (selected n) =
      insert 1 ((smoothBox P B).image (·+1)) := by
    ext a
    simp only [mem_filter,mem_Icc,mem_insert,mem_image,smoothBox]
    constructor
    · rintro ⟨⟨ha,haB⟩,hs⟩
      by_cases hh : a=1
      · exact Or.inl hh
      · exact Or.inr ⟨a-1,⟨⟨by omega,by omega⟩,(hp a (by omega) haB).mp hs⟩,by omega⟩
    · rintro (rfl|⟨m,⟨⟨hm,hmB⟩,hs⟩,rfl⟩)
      · exact ⟨⟨le_rfl,hB⟩,h1⟩
      · have hh : m+1-1=m := by omega
        exact ⟨⟨by omega,by omega⟩,(hp _ (by omega) (by omega)).mpr (by simpa only [hh] using hs)⟩
  unfold prefixWeight
  rw [he,sum_insert]
  · rw [sum_image]
    · simp
    · intro a ha b hb h
      change a+1=b+1 at h
      omega
  · intro h
    obtain ⟨m,hm,heq⟩ := mem_image.mp h
    have hm' := (mem_Icc.mp (mem_filter.mp hm).1).1
    omega

theorem exists_exact_prefix_weight (P : Finset ℕ) (hP : Packet P) (B : ℕ) (hB : 1≤B) :
    ∃ n, B<n ∧ prefixWeight n B = 1+∑ m∈smoothBox P B, (1:ℝ)/(m+1:ℕ) ∧
      ∀ a, 1<a → a≤B → selected n a → ∀ q, Nat.Prime q → q∣n-a → B<q := by
  obtain ⟨n,hn,_,h1,hp⟩ := exists_exact_packet_prefix P hP B
  exact ⟨n,hn,exact_prefix_weight hB h1 (fun a ha haB => (hp a ha haB).1),
    fun a ha haB hs => (hp a ha haB).2 hs⟩


/-- The rough offsets in the paper's sense, restricted to an accepted prefix. -/
def RoughAt (n a : ℕ) : Prop :=
  ∀ p, Nat.Prime p → p∣n-a → a<p*p

noncomputable def roughPrefixWeight (n B : ℕ) : ℝ :=
  open Classical in ∑ a ∈ (Icc 1 B).filter (fun a => selected n a ∧ RoughAt n a), (1:ℝ)/a

theorem rough_prefix_eq_full {n B : ℕ}
    (h : ∀ a, 1<a → a≤B → selected n a → ∀ q, Nat.Prime q → q∣n-a → B<q) :
    roughPrefixWeight n B = prefixWeight n B := by
  classical
  unfold roughPrefixWeight prefixWeight
  congr 1
  ext a
  simp only [mem_filter,mem_Icc]
  constructor
  · intro ha
    exact ⟨ha.1,ha.2.1⟩
  · rintro ⟨⟨ha,haB⟩,hs⟩
    refine ⟨⟨ha,haB⟩,hs,?_⟩
    intro p hp hd
    have hp2 := hp.two_le
    by_cases he : a=1
    · subst a; nlinarith
    · have hh := h a (by omega) haB hs p hp hd
      nlinarith

#print axioms rough_prefix_eq_full

theorem prime_product_dvd (Q : Finset ℕ) (m : ℕ)
    (hpr : ∀ q∈Q,Nat.Prime q) (hd : ∀ q∈Q,q∣m) :
    (∏ q∈Q,q) ∣ m := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert q Q hnot ih =>
    rw [prod_insert hnot]
    have hq := hpr q (mem_insert_self _ _)
    have hcop : q.Coprime (∏ p∈Q,p) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p hp
      apply hq.coprime_iff_not_dvd.mpr
      intro h
      rcases (hpr p (mem_insert_of_mem hp)).eq_one_or_self_of_dvd q h with he|he
      · exact hq.ne_one he
      · exact hnot (he.symm ▸ hp)
    exact hcop.mul_dvd_of_dvd_of_dvd (hd q (mem_insert_self _ _))
      (ih (fun p hp => hpr p (mem_insert_of_mem hp)) (fun p hp => hd p (mem_insert_of_mem hp)))

/-- Exact height price: the entire excluded-prime product divides n−1.
The cutoff cannot be traded for a uniform inexpensive endpoint. -/
theorem packet_height_cost (P : Finset ℕ) (B n : ℕ) (hn : 1<n)
    (hother : ∀ q, Nat.Prime q → q≤B → q∉P → n ≡ 1 [MOD q]) :
    (∏ q∈((range (B+1)).filter (fun q => q.Prime ∧ q∉P)),q) ∣ n-1 ∧
      (∏ q∈((range (B+1)).filter (fun q => q.Prime ∧ q∉P)),q) ≤ n-1 := by
  classical
  let Q := (range (B+1)).filter (fun q => q.Prime ∧ q∉P)
  have h : (∏ q∈Q,q)∣n-1 := prime_product_dvd Q _ (fun q hq => (mem_filter.mp hq).2.1) (fun q hq => by
    have hh := mem_filter.mp hq
    have hqB := mem_range.mp hh.1
    exact Nat.modEq_zero_iff_dvd.mp ((hother q hh.2.1 (by omega) hh.2.2).sub (by omega) (by omega) (Nat.ModEq.refl 1)))
  exact ⟨h,Nat.le_of_dvd (by omega) h⟩

#print axioms packet_height_cost
#print axioms exists_exact_packet_prefix
#print axioms exists_exact_prefix_weight
end Erdos460.ActualPacketDelay
