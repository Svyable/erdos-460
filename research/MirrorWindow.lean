import research.HeightNearby

open Finset Filter Topology
namespace Erdos460.HeightSieve
open DeepBlocks

/-- One set of marks pays the entire closed window, including the two ends. -/
def Window (C : ℝ) (c r : ℕ) : Prop :=
  r ≤ c ∧ ∃ S : Finset ℕ, ∀ n : ℕ, c-r ≤ n → n ≤ c+r →
    S ⊆ roughSet n ∧ (∀ m ∈ S, Nat.log 8 n < n-m) ∧ C < weight n S

theorem Window.pays {C : ℝ} {c r : ℕ} (h : Window C c r) {n : ℕ}
    (hl : c-r ≤ n) (hr : n ≤ c+r) : C < past n (Nat.log 8 n) := by
  classical
  obtain ⟨_,S,hs⟩ := h
  obtain ⟨h1,h2,h3⟩ := hs n hl hr
  apply h3.trans_le
  unfold past weight
  exact sum_le_sum_of_subset_of_nonneg
    (fun m hm => mem_filter.mpr ⟨h1 hm,h2 m hm⟩) (fun _ _ _ => by positivity)

theorem Window.mirror {C : ℝ} {c r : ℕ} (h : Window C c r) (j : ℕ) (hj : j ≤ r) :
    C < past (c-j) (Nat.log 8 (c-j)) ∧ C < past (c+j) (Nat.log 8 (c+j)) :=
  ⟨h.pays (by omega) (by omega), h.pays (by omega) (by omega)⟩

/-- The rightmost donor can lose at most one unit to the band (L,2L]. -/
theorem reserve (t : ℕ) : past t (Nat.log 8 t) ≤ past t (2*Nat.log 8 t) + 1 := by
  classical
  let L := Nat.log 8 t
  let U := (roughSet t).filter fun m => L < t-m
  let B := U.filter fun m => ¬ 2*L < t-m
  have he : weight t (U.filter fun m => 2*L < t-m) + weight t B = past t L :=
    sum_filter_add_sum_filter_not (s:=U) (p:=fun m => 2*L < t-m)
      (f:=fun m => (1:ℝ)/((t-m:ℕ):ℝ))
  have hb : B ⊆ Ico (t-2*L) (t-L) := by
    intro m hm
    obtain ⟨hm',h1⟩ := mem_filter.mp hm
    have h2 := (mem_filter.mp hm').2
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hc := card_le_card hb
  rw [Nat.card_Ico] at hc
  have hw : weight t B ≤ 1 := by
    unfold weight
    calc
      _ ≤ ∑ _m ∈ B, (1:ℝ)/((L+1:ℕ):ℝ) := by
        refine sum_le_sum fun m hm => ?_
        have hl := (mem_filter.mp (mem_filter.mp hm).1).2
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show L+1 ≤ t-m by omega))
      _ ≤ 1 := by
        rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_one (by positivity)]
        exact_mod_cast (show B.card ≤ L+1 by omega)
  change past t L ≤ past t (2*L) + 1
  rw [← he]
  refine add_le_add ?_ hw
  unfold past weight
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro m hm
  obtain ⟨hm',h1⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨(mem_filter.mp hm').1,h1⟩

/-- A window with an explicit upper bound on all witness offsets. -/
def LocalWindow (C : ℝ) (c r U : ℕ) : Prop :=
  r ≤ c ∧ ∃ S : Finset ℕ, (∀ m ∈ S, m < c ∧ c-m ≤ U) ∧
    ∀ n : ℕ, c-r ≤ n → n ≤ c+r →
    S ⊆ roughSet n ∧ (∀ m ∈ S, Nat.log 8 n < n-m) ∧ C < weight n S

theorem LocalWindow.window {C : ℝ} {c r U : ℕ} (h : LocalWindow C c r U) :
    Window C c r := by
  obtain ⟨h,S,_,hs⟩ := h
  exact ⟨h,S,hs⟩

theorem local_donor {C : ℝ} {t c r D U : ℕ} (hd : Nat.log 8 t ≤ D) (hc : r ≤ c) (hr : c+r ≤ t)
    (hl : t ≤ c-r+D) (ht : C < stripMass t (2*D) U) : LocalWindow C c r U := by
  classical
  let S := (roughSet t).filter fun m => 2*D < t-m ∧ t-m ≤ U
  have hx : C < weight t S := ht
  refine ⟨hc,S,?_,?_⟩
  · intro m hm
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hm
    omega
  intro n hn hu
  have hnt : n ≤ t := by omega
  have hlog : Nat.log 8 n ≤ Nat.log 8 t := Nat.log_mono_right hnt
  have hp (m : ℕ) (hm : m ∈ S) : Nat.log 8 n < n-m := by
    have := (mem_filter.mp hm).2.1
    omega
  refine ⟨?_,hp,hx.trans_le ?_⟩
  · intro m hm
    obtain ⟨hi,h⟩ := mem_filter.mp (mem_filter.mp hm).1
    have := hp m hm
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hi).1,by omega⟩,?_⟩
    rcases h with he|he
    · exact Or.inl he
    · exact Or.inr fun p hq hd => (Nat.sub_le_sub_right hnt m).trans_lt (he p hq hd)
  · unfold weight
    refine sum_le_sum fun m hm => ?_
    have := hp m hm
    exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n-m by omega))
      (by exact_mod_cast Nat.sub_le_sub_right hnt m)

theorem wide_donor {C : ℝ} {t c r D : ℕ} (hd : Nat.log 8 t ≤ D) (hc : r ≤ c) (hr : c+r ≤ t)
    (hl : t ≤ c-r+D) (ht : C < past t (2*D)) : Window C c r := by
  apply LocalWindow.window (U:=t)
  refine local_donor hd hc hr hl (ht.trans_le ?_)
  unfold past stripMass weight
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro m hm
  obtain ⟨hm',he⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hm',he,Nat.sub_le _ _⟩

theorem donor {C : ℝ} {t c r : ℕ} (hc : r ≤ c) (hr : c+r ≤ t)
    (hl : t ≤ c-r+Nat.log 8 t) (ht : C+1 < past t (Nat.log 8 t)) : Window C c r := by
  apply wide_donor le_rfl hc hr hl
  linarith [reserve t]

/-- After choosing the donor, center its window in any prescribed class.
The modulus and radius share one exact length budget. -/
theorem center {C : ℝ} {t D r : ℕ} (x : ℕ) (hd : 0 < D)
    (hlen : 2*r+D ≤ Nat.log 8 t) (ht : C+1 < past t (Nat.log 8 t)) :
    ∃ c, c % D = x % D ∧ t < c+r+D ∧ c+r ≤ t ∧ Window C c r := by
  let y := x%D
  let u := (t-r-y)%D
  have hy : y < D := Nat.mod_lt _ hd
  have hu : u < D := Nat.mod_lt _ hd
  have hu' : u ≤ t-r-y := Nat.mod_le _ _
  have hlt : Nat.log 8 t ≤ t := Nat.log_le_self _ _
  have hd' : D ∣ t-r-u-y := by
    rw [show t-r-u-y=t-r-y-u by omega]
    exact Nat.dvd_sub_mod _
  refine ⟨t-r-u,?_,by omega,by omega,donor (by omega) (by omega) (by omega) ht⟩
  have he : y ≡ t-r-u [MOD D] := (Nat.modEq_iff_dvd' (by omega : y ≤ t-r-u)).mpr hd'
  exact he.symm.trans (Nat.mod_modEq _ _)

/-- One donor serves all budgets and all classes at once. -/
theorem local_windows (hm : DensityOne.MertensLower) (C : ℝ) :
    ∃ M K : ℕ, ∀ X ≥ K, let L := Nat.log 8 X;
      ∃ t < X + L + reach M (X+L), X+L ≤ t ∧
        ∀ r D : ℕ, 0 < D → 2*r+D ≤ L → ∀ x : ℕ,
          ∃ c, c % D = x % D ∧ X ≤ c-r ∧ c+r ≤ t ∧ Window C c r := by
  obtain ⟨M,K,h⟩ := near_all hm (C+1)
  refine ⟨M,K,?_⟩
  intro X hx L
  obtain ⟨i,hi,ht⟩ := (h (X+L) (by omega)).2
  refine ⟨X+L+i,by omega,by omega,?_⟩
  intro r D hd hb x
  have hl : L ≤ Nat.log 8 (X+L+i) := Nat.log_mono_right (by omega : X ≤ X+L+i)
  obtain ⟨c,he,hlow,hup,hw⟩ := center x hd (hb.trans hl) ht
  exact ⟨c,he,by omega,hup,hw⟩

/-- The full residue topology, with one coordinate per positive modulus. -/
def address (n : ℕ) : ℕ → ℕ := fun j => n % (j+1)

theorem shadows (hm : DensityOne.MertensLower) (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, (∀ j, j ≤ g j ∧ Window j (g j) j) ∧
      ∀ k, ∀ᶠ j in atTop, address (g j) k = address (f j) k := by
  have step (j : ℕ) : ∃ c, j ≤ c ∧ Window j c j ∧
      c % (j+1).factorial = f j % (j+1).factorial := by
    obtain ⟨_,K,hK⟩ := near_all hm ((j:ℝ)+1)
    let X := K+8^(2*j+(j+1).factorial)
    obtain ⟨i,_,hi⟩ := (hK X (Nat.le_add_right _ _)).2
    have hl : 2*j+(j+1).factorial ≤ Nat.log 8 (X+i) :=
      Nat.le_log_of_pow_le (by decide) (le_trans (Nat.le_add_left _ K) (Nat.le_add_right X i))
    obtain ⟨c,he,_,_,hw⟩ := center (f j) (Nat.factorial_pos _) hl hi
    exact ⟨c,hw.1,hw,he⟩
  choose g hg using step
  refine ⟨g,fun j => ⟨(hg j).1,(hg j).2.1⟩,?_⟩
  intro k
  filter_upwards [eventually_ge_atTop k] with j hj
  have he : g j ≡ f j [MOD (j+1).factorial] := (hg j).2.2
  exact he.of_dvd (Nat.dvd_factorial (by omega : 0 < k+1) (by omega : k+1 ≤ j+1))

theorem dense_windows (hm : DensityOne.MertensLower) (C : ℝ) (R K : ℕ) :
    closure (address '' {c | K ≤ c ∧ ∃ r ≥ R, Window C c r}) = closure (Set.range address) := by
  apply le_antisymm (closure_mono (Set.image_subset_range _ _))
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨x,rfl⟩
  obtain ⟨g,hg,h⟩ := shadows hm (fun _ => x)
  have ht : Tendsto (fun j => address (g j)) atTop (𝓝 (address x)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    exact tendsto_const_nhds.congr' ((h k).mono fun _ he => he.symm)
  apply mem_closure_of_tendsto ht
  obtain ⟨N,hN⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop K,eventually_ge_atTop R] with j hn hk hr
  refine ⟨g j,⟨hk.trans (hg j).1,j,hr,?_⟩,rfl⟩
  obtain ⟨hl,S,hs⟩ := (hg j).2
  refine ⟨hl,S,?_⟩
  intro n h1 h2
  obtain ⟨ha,hb,hc⟩ := hs n h1 h2
  exact ⟨ha,hb,(hN.trans_le (by exact_mod_cast hn)).trans hc⟩

end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.Window.mirror
#print axioms Erdos460.HeightSieve.center
#print axioms Erdos460.HeightSieve.shadows
#print axioms Erdos460.HeightSieve.dense_windows
#print axioms Erdos460.HeightSieve.local_windows
