import research.Fourth
import research.DeepBlocks

open Finset Filter Erdos460.DensityOne Erdos460.PeriodVariance
open scoped Topology
namespace Erdos460.Distinct
open Fourth DeepBlocks ProblemSpec

/-- Possible endpoints, with no primality test needed in this upper envelope. -/
def layer (N a b h : ℕ) : Finset ℕ :=
  (Icc 1 (2*N/(h*(h+1)))).image fun k => k*((h+a)*(h+b))-h

def bad (N B : ℕ) : Finset ℕ :=
  (Ico B N).biUnion fun a => (range a).biUnion fun b =>
    (Ico (a^3) N).biUnion (layer N a b)

private theorem union_cost (S : Finset ℕ) (f : ℕ → Finset ℕ) (g : ℕ → ℝ)
    (h : ∀ i ∈ S, ((f i).card : ℝ) ≤ g i) :
    ((S.biUnion f).card : ℝ) ≤ ∑ i ∈ S, g i := by
  calc
    _ ≤ ((∑ i ∈ S, (f i).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ _ := by rw [Nat.cast_sum]; exact sum_le_sum h

private theorem telescope (L N : ℕ) (hL : 0 < L) :
    (∑ i ∈ Ico L N, (1:ℝ) / (i*(i+1:ℝ))) ≤ 1/L := by
  by_cases hn : L ≤ N
  · calc
      _ = -(∑ i ∈ Ico L N, ((1:ℝ)/((i+1:ℕ):ℝ) - 1/i)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hi' : (0:ℝ) < i := by exact_mod_cast hL.trans_le (mem_Ico.mp hi).1
        push_cast
        field_simp
        ring
      _ ≤ _ := by
        rw [sum_Ico_sub (f := fun i : ℕ => (1:ℝ)/i) hn]
        linarith [show 0 ≤ (1:ℝ)/N by positivity]
  · rw [Ico_eq_empty_of_le (by omega),sum_empty]
    positivity

theorem collision_bound (N B : ℕ) (hb : 0 < B) :
    ((bad N B).card : ℝ) ≤ 4*N/B := by
  have one (a b : ℕ) (ha : 0 < a) :
      (((Ico (a^3) N).biUnion (layer N a b)).card : ℝ) ≤ (2*N:ℝ)/a^3 := by
    calc
      _ ≤ ∑ h ∈ Ico (a^3) N, (2*N:ℝ)*(1/(h*(h+1:ℝ))) := by
        apply union_cost
        intro h hh
        have hp : 0 < h := (pow_pos ha 3).trans_le (mem_Ico.mp hh).1
        have hc : (layer N a b h).card ≤ 2*N/(h*(h+1)) := by
          unfold layer
          exact card_image_le.trans (by rw [Nat.card_Icc,Nat.add_sub_cancel])
        have hd := (Nat.le_div_iff_mul_le (by positivity : 0 < h*(h+1))).mp hc
        rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
        exact_mod_cast hd
      _ ≤ _ := by
        rw [← mul_sum]
        have hx := mul_le_mul_of_nonneg_left (telescope (a^3) N (by positivity))
          (by positivity : (0:ℝ) ≤ 2*N)
        rw [Nat.cast_pow, ← mul_div_assoc, mul_one] at hx
        exact hx
  calc
    _ ≤ ∑ a ∈ Ico B N, (4*N:ℝ)*(1/(a*(a+1:ℝ))) := by
      unfold bad
      apply union_cost
      intro a ha
      have ha' := hb.trans_le (mem_Ico.mp ha).1
      have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha'
      have h0 : (0:ℝ) < a := by positivity
      calc
        _ ≤ ∑ _b ∈ range a, (2*N:ℝ)/a^3 :=
          union_cost _ _ _ fun b _ => one a b ha'
        _ ≤ _ := by
          rw [sum_const,card_range,nsmul_eq_mul]
          field_simp
          nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) N)]
    _ ≤ _ := by
      rw [← mul_sum]
      have hx := mul_le_mul_of_nonneg_left (telescope B N hb) (by positivity : (0:ℝ) ≤ 4*N)
      rwa [← mul_div_assoc, mul_one] at hx

def expires (n a : ℕ) : ℕ := (n-a) + (n-a).minFac

def pool (n B : ℕ) : Finset ℕ :=
  (Icc 1 (n-2)).filter fun a => B ≤ a ∧ RoughAt (a^4) a n

theorem member {n B a : ℕ} (ha : a ∈ pool n B) :
    0 < a ∧ B ≤ a ∧ a+2 ≤ n ∧ a^4 < (n-a).minFac ∧
      Live n (expires n a,(n-a).minFac) := by
  obtain ⟨hi,hb,hr⟩ := mem_filter.mp ha
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have hp := Nat.minFac_prime (show n-a ≠ 1 by omega)
  have hd : a^4 < (n-a).minFac := by
    by_contra! hl
    apply hr _ (Nat.mem_primesLE.mpr ⟨hl,hp⟩)
    rw [← Int.natCast_sub (by omega : a ≤ n)]
    exact Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)
  have hle : a ≤ a^4 := by simpa using Nat.pow_le_pow_right h1 (show 1 ≤ 4 by decide)
  refine ⟨h1,hb,by omega,hd,?_⟩
  change (n-a).minFac < n-a+(n-a).minFac ∧ n-a+(n-a).minFac-(n-a).minFac < n ∧
    n < n-a+(n-a).minFac ∧ (n-a+(n-a).minFac-(n-a).minFac).minFac = (n-a).minFac
  rw [Nat.add_sub_cancel]
  exact ⟨by omega,by omega,by omega,rfl⟩

private theorem clash {n N B a b : ℕ} (hn : n < N) (hB : 2 ≤ B)
    (ha : a ∈ pool n B) (hb : b ∈ pool n B) (hba : b < a)
    (he : expires n a = expires n b) : n ∈ bad N B := by
  obtain ⟨_,hla,han,hpow,hx⟩ := member ha
  obtain ⟨_,_,hbn,_,_⟩ := member hb
  let h := expires n a - n
  have ht : n < expires n a := hx.2.2.1
  have hp : (n-a).minFac = h+a := by unfold h; unfold expires at *; omega
  have hq : (n-b).minFac = h+b := by unfold h; unfold expires at *; omega
  have h3 : a^3 ≤ h := by
    have hle : a ≤ a^3 := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < a) (show 1 ≤ 3 by decide)
    have := Nat.mul_le_mul_left (a^3) (by omega : 2 ≤ a)
    rw [show a^4 = a^3*a by ring] at hpow
    omega
  have hu := Nat.minFac_le (show 0 < n-a by omega)
  have hpos : 0 < h := by unfold h; omega
  have hpa : (h+a).Prime := hp ▸ Nat.minFac_prime (show n-a ≠ 1 by omega)
  have hpb : (h+b).Prime := hq ▸ Nat.minFac_prime (show n-b ≠ 1 by omega)
  have hpq := (Nat.coprime_primes hpa hpb).mpr (by omega)
  have hd : (h+a)*(h+b) ∣ n+h := by
    apply hpq.mul_dvd_of_dvd_of_dvd
    · have := Nat.dvd_add (Nat.minFac_dvd (n-a)) (dvd_refl (n-a).minFac)
      rwa [hp,show n-a+(h+a)=n+h by omega] at this
    · have := Nat.dvd_add (Nat.minFac_dvd (n-b)) (dvd_refl (n-b).minFac)
      rwa [hq,show n-b+(h+b)=n+h by omega] at this
  obtain ⟨k,hk⟩ := hd
  rw [Nat.mul_comm] at hk
  refine mem_biUnion.mpr ⟨a,mem_Ico.mpr ⟨hla,by omega⟩,mem_biUnion.mpr
    ⟨b,mem_range.mpr hba,mem_biUnion.mpr ⟨h,mem_Ico.mpr ⟨h3,by omega⟩,?_⟩⟩⟩
  refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,?_⟩,by omega⟩
  · by_contra! hz
    rw [show k=0 by omega,zero_mul] at hk
    omega
  · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have hh : h*(h+1) ≤ (h+a)*(h+b) := by
      rw [Nat.mul_comm h]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact (Nat.mul_le_mul_left k hh).trans (by omega)

theorem separate {n N B : ℕ} (hn : n < N) (hB : 2 ≤ B) (hgood : n ∉ bad N B) :
    Set.InjOn (expires n) (pool n B : Set ℕ) := by
  intro a ha b hb he
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (hgood (clash hn hB hb ha h he.symm))
  · exact h
  · exact False.elim (hgood (clash hn hB ha hb h he))

/-- Every retained offset is well inside its lifetime. No two marks
can be charged to the same expiry time. -/
def Packet (n L : ℕ) (C : ℝ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ pool n L ∧ Set.InjOn (expires n) (S : Set ℕ) ∧
    C < ∑ a ∈ S, (1:ℝ)/a

theorem packet_pays {n L : ℕ} {C : ℝ} (h : Packet n L C) :
    C < past n (L-1) ∧ C < forcedWeight n ∧
      ∀ b A, Greedy b n A → C < weight n A := by
  classical
  obtain ⟨S,hs,_,hc⟩ := h
  let f := fun a => n-a
  have hsub : S.image f ⊆ (roughSet n).filter (fun m => L-1 < n-m) := by
    intro m hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨ha1,hl,hn,hd,_⟩ := member (hs ha)
    have h4 : a ≤ a^4 := by simpa using Nat.pow_le_pow_right ha1 (show 1 ≤ 4 by decide)
    unfold f
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,Or.inr ?_⟩,by omega⟩
    intro p hp hpm
    have := Nat.minFac_le_of_dvd hp.two_le hpm
    omega
  have hi : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb he
    have := (member (hs ha)).2.2.1
    have := (member (hs hb)).2.2.1
    unfold f at he
    omega
  have hmass : C < weight n (S.image f) := by
    unfold weight
    rw [sum_image hi]
    apply hc.trans_le
    refine sum_le_sum fun a ha => ?_
    have := (member (hs ha)).2.2.1
    rw [show n-f a=a by unfold f; omega]
  have ht : C < past n (L-1) :=
    hmass.trans_le (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  have hf := ht.trans_le (past_le (n:=n) le_rfl (by omega))
  refine ⟨ht,hf,?_⟩
  intro b A hG
  rw [full_split hG]
  exact hf.trans_le (le_add_of_nonneg_right (weight_nonneg _ _))

theorem strip (n B : ℕ) :
    score (n-2) n ≤ (∑ a ∈ pool n B, (1:ℝ)/a) + B := by
  let S := Icc 1 (n-2)
  let f := fun a : ℕ => hit a n / a
  have he : score (n-2) n =
      (∑ a ∈ S with B ≤ a, f a) + ∑ a ∈ S with ¬ B ≤ a, f a :=
    (sum_filter_add_sum_filter_not S (fun a => B ≤ a) f).symm
  rw [he]
  apply add_le_add
  · unfold S f hit pool
    rw [sum_filter,sum_filter]
    refine sum_le_sum fun a ha => ?_
    by_cases h : B ≤ a <;> by_cases hr : RoughAt (a^4) a n <;> simp [h,hr]
  · let R := S.filter fun a => ¬ B ≤ a
    have hs : R ⊆ range B := fun a ha => mem_range.mpr (lt_of_not_ge (mem_filter.mp ha).2)
    calc
      _ ≤ ∑ _a ∈ R, (1:ℝ) := by
        refine sum_le_sum fun a ha => ?_
        have h1 := (mem_Icc.mp (mem_filter.mp ha).1).1
        unfold f hit
        split
        · exact div_le_self (by norm_num) (by exact_mod_cast h1)
        · simp
      _ ≤ (B:ℝ) := by
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (card_le_card hs).trans_eq (card_range B)

open Classical in
noncomputable def misses (L : ℕ) (C : ℝ) (N : ℕ) :=
  ((range N).filter fun n => ¬Packet n L C).card

theorem miss_bound (L B N : ℕ) (C : ℝ) (hb : 2 ≤ B) (hl : L ≤ B) :
    (misses L C N : ℝ) ≤ 4*N/B + lowCount (fun n => score (n-2) n) (C+B) N := by
  classical
  have hs : ((range N).filter fun n => ¬Packet n L C) ⊆
      bad N B ∪ ((range N).filter fun n => score (n-2) n ≤ C+B) := by
    intro n hn
    obtain ⟨hn,hnp⟩ := mem_filter.mp hn
    apply mem_union.mpr
    by_cases hbad : n ∈ bad N B
    · exact Or.inl hbad
    right
    refine mem_filter.mpr ⟨hn,?_⟩
    by_contra! hx
    apply hnp
    refine ⟨pool n B,?_,separate (mem_range.mp hn) hb hbad,?_⟩
    · intro a ha
      obtain ⟨hi,hb',hr⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hi,hl.trans hb',hr⟩
    · linarith [strip n B]
  have hcount : misses L C N ≤ (bad N B).card + lowCount (fun n => score (n-2) n) (C+B) N :=
    (card_le_card hs).trans (card_union_le _ _)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hcount
  rw [Nat.cast_add] at hc
  exact hc.trans (add_le_add_left (collision_bound N B (by omega)) _)

theorem density_of_mertens (hm : MertensLower) (L : ℕ) (C : ℝ) :
    Tendsto (fun N : ℕ => (misses L C N : ℝ)/N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨u,hu⟩ := exists_nat_gt (8/ε)
  let B := u+L+2
  have hb : (0:ℝ) < B := by positivity
  have h8 : 8/ε < (B:ℝ) := hu.trans_le (by exact_mod_cast (show u ≤ B by omega))
  have he' : (4:ℝ)/B < ε/2 := by
    rw [div_lt_iff₀ hb]
    linarith [(div_lt_iff₀ he).mp h8]
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp (low_score hm (C+B)) (ε/2) (by positivity)
  refine ⟨K+1,fun N hn => ?_⟩
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hK' := hK N (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hK' ⊢
  calc
    _ ≤ (4*N/B + lowCount (fun n => score (n-2) n) (C+B) N : ℝ)/N :=
      div_le_div_of_nonneg_right (miss_bound L B N C (by omega) (by omega)) hp.le
    _ = 4/B + (lowCount (fun n => score (n-2) n) (C+B) N : ℝ)/N := by
      rw [add_div]
      congr 1
      field_simp
    _ < ε := by linarith


/-- A low endpoint rules out every later packet whose marks predate it,
even if the horizon is chosen after seeing the endpoint. -/
theorem no_future {n t D : ℕ} {C : ℝ} (h : forcedWeight n ≤ C)
    (hn : n ≤ t) (ht : t ≤ n+D) : ¬ Packet t (D+1) C := by
  intro hp
  have hw := (packet_pays hp).1
  rw [Nat.add_sub_cancel] at hw
  exact (not_lt_of_ge ((past_le hn ht).trans h)) hw

/-- A single sparse class per target suffices; the modulus is allowed
to depend on the target. The pointwise hypothesis remains open. -/
theorem sparse_close (b : Bool) (r : ℕ)
    (h : ∀ C : ℝ, ∃ D K : ℕ, 0 < D ∧ ∀ t ≥ K, D ∣ t-r → Packet t (D+1) C) :
    RoughDiverges b ∧ FullDiverges b := by
  suffices hr : RoughDiverges b from ⟨hr,full_yes_of_rough_yes b hr⟩
  intro C
  obtain ⟨D,K,hd,hK⟩ := h C
  refine ⟨K+r,?_⟩
  intro n hn _ _
  change C < forcedWeight n
  by_contra! hlow
  let u := (n-r)%D
  have hu : u < D := Nat.mod_lt _ hd
  have hu' : u ≤ n-r := Nat.mod_le _ _
  have ht : D ∣ n+D-u-r := by
    rw [show n+D-u-r = n-r-u+D by omega]
    exact dvd_add (Nat.dvd_sub_mod _) (dvd_refl _)
  exact no_future (D:=D) (t:=n+D-u) hlow (by omega) (by omega) (hK (n+D-u) (by omega) ht)

end Erdos460.Distinct

#print axioms Erdos460.Distinct.collision_bound
#print axioms Erdos460.Distinct.separate
#print axioms Erdos460.Distinct.packet_pays
#print axioms Erdos460.Distinct.miss_bound
#print axioms Erdos460.Distinct.density_of_mertens
#print axioms Erdos460.Distinct.no_future
#print axioms Erdos460.Distinct.sparse_close
