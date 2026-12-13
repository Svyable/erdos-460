import Finite

namespace Erdos460PowerBands

/-- The j-th power-scale boundary, suited to the late-edge cutoff d ≤ b^K. -/
def cut (K j : ℕ) : ℕ := 2 ^ (K ^ j)

/-- The band of a demand d is determined by its two neighboring boundaries. -/
def band (K j d : ℕ) : Prop := cut K j ≤ d ∧ d < cut K (j + 1)

def touches (K b j : ℕ) : Prop := ∃ d, band K j d ∧ b < d ∧ d ≤ b ^ K

theorem cut_step (K j : ℕ) : cut K (j+1) = cut K j ^ K := by
  unfold cut
  rw [pow_succ, pow_mul]

theorem cut_mono {K : ℕ} (hK : 1 ≤ K) : Monotone (cut K) := by
  intro i j hij
  unfold cut
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.pow_le_pow_right hK hij

/-- One sufficiently late owner cannot touch two non-neighboring power bands. -/
theorem no_skip {K b i j : ℕ} (hK : 1 ≤ K) (hij : i + 2 ≤ j)
    (hi : touches K b i) (hj : touches K b j) : False := by
  obtain ⟨d, ⟨_, hd⟩, hbd, _⟩ := hi
  obtain ⟨e, ⟨he, _⟩, _, heb⟩ := hj
  have hpow := Nat.pow_lt_pow_left (hbd.trans hd) (show K ≠ 0 by omega)
  have hcut : cut K (i+2) ≤ cut K j := cut_mono hK hij
  rw [← cut_step] at hpow
  exact (not_lt_of_ge (hcut.trans (he.trans heb))) hpow

/-- Exact coverage bound for any finite set of local allocations.
An owner can spend its local budget in at most two power bands. -/
theorem combine_local_budgets {K b : ℕ} (hK : 1 ≤ K) (J : Finset ℕ)
    (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ j ∈ J, w j ≤ C)
    (hlocal : ∀ j ∈ J, w j ≠ 0 → touches K b j) :
    ∑ j ∈ J, w j ≤ 2 * C := by
  classical
  let S := J.filter (fun j => w j ≠ 0)
  have hS : ∀ j ∈ S, touches K b j := by
    intro j hj
    exact hlocal j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  have heq : ∑ j ∈ S, w j = ∑ j ∈ J, w j := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : w j = 0 <;> simp [hj]
  have hcard : S.card ≤ 2 := by
    by_cases hempty : S.Nonempty
    · let i := S.min' hempty
      have hi : i ∈ S := Finset.min'_mem _ _
      have hsi : S ⊆ {i, i+1} := by
        intro j hj
        have hle : i ≤ j := Finset.min'_le _ _ hj
        have hlt : j < i+2 := by
          by_contra! h
          exact no_skip hK h (hS _ hi) (hS _ hj)
        have hj' : j = i ∨ j = i+1 := by omega
        simpa using hj'
      exact (Finset.card_le_card hsi).trans (by simp)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hempty]
  rw [← heq]
  calc
    ∑ j ∈ S, w j ≤ ∑ _j ∈ S, C := Finset.sum_le_sum fun j hj => hbound j (Finset.mem_filter.mp hj).1
    _ = S.card * C := by simp
    _ ≤ 2 * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC

/-- A pointwise same-endpoint consequence: independently certified local
allocations can be summed without paying unbounded cross-band owner reuse. -/
theorem aggregate_late_demands {K : ℕ} (hK : 1 ≤ K) (J B : Finset ℕ)
    (demand : ℕ → ℝ) (alloc : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hrows : ∀ j ∈ J, demand j ≤ ∑ b ∈ B, alloc b j)
    (hcols : ∀ b ∈ B, ∀ j ∈ J, alloc b j ≤ C * (1 / (b : ℝ)))
    (hsupp : ∀ b ∈ B, ∀ j ∈ J, alloc b j ≠ 0 → touches K b j) :
    ∑ j ∈ J, demand j ≤ (2 * C) * ∑ b ∈ B, 1 / (b : ℝ) := by
  calc
    ∑ j ∈ J, demand j ≤ ∑ j ∈ J, ∑ b ∈ B, alloc b j := Finset.sum_le_sum hrows
    _ = ∑ b ∈ B, ∑ j ∈ J, alloc b j := Finset.sum_comm
    _ ≤ ∑ b ∈ B, 2 * (C * (1 / (b : ℝ))) := by
      apply Finset.sum_le_sum
      intro b hb
      exact combine_local_budgets hK J (alloc b) _ (by positivity) (hcols b hb) (hsupp b hb)
    _ = (2 * C) * ∑ b ∈ B, 1 / (b : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- If candidate mass is split between selected rows and locally allocated
late-rejected rows, the exact global charge is 1 + 2C. -/
theorem aggregate_candidate_mass {K : ℕ} (hK : 1 ≤ K) (J B : Finset ℕ)
    (candidate selected rejected : ℕ → ℝ) (alloc : ℕ → ℕ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hsplit : ∀ j ∈ J, candidate j ≤ selected j + rejected j)
    (hselected : ∑ j ∈ J, selected j ≤ ∑ b ∈ B, 1 / (b : ℝ))
    (hrows : ∀ j ∈ J, rejected j ≤ ∑ b ∈ B, alloc b j)
    (hcols : ∀ b ∈ B, ∀ j ∈ J, alloc b j ≤ C * (1 / (b : ℝ)))
    (hsupp : ∀ b ∈ B, ∀ j ∈ J, alloc b j ≠ 0 → touches K b j) :
    ∑ j ∈ J, candidate j ≤ (1 + 2 * C) * ∑ b ∈ B, 1 / (b : ℝ) := by
  have h := aggregate_late_demands hK J B rejected alloc C hC hrows hcols hsupp
  calc
    ∑ j ∈ J, candidate j ≤ ∑ j ∈ J, (selected j + rejected j) :=
      Finset.sum_le_sum hsplit
    _ = (∑ j ∈ J, selected j) + (∑ j ∈ J, rejected j) := Finset.sum_add_distrib
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add hselected h

/-- A configured late prime first appears at the chosen owner. Any further
rough hit containing it is rejected, with that owner its only blocker. -/
theorem unique_blocker_star {n b p : ℕ} {S : Finset ℕ}
    (hG : Erdos460.Greedy true n S) (hb₀ : 0 < b) (hbn : b < n)
    (hp : p.Prime) (hpn : ¬ p ∣ n) (hpown : p ∣ n-b)
    (hlarge : ∀ r, r.Prime → r ∣ n-b → r ≠ p → b < r)
    (hearly : ∀ a, 0 < a → a < b → p ∣ n-a → ¬ Nat.Coprime (n-a) n)
    {d : ℕ} (hbd : b < d) (hdn : d < n) (hpd : p ∣ n-d)
    (hrow : ∀ r, r.Prime → r ∣ n-d → r ≠ p → d < r) :
    n-b ∈ S ∧ n-d ∉ S ∧
      ∀ a, a < d → n-a ∈ S → ¬ Nat.Coprime (n-a) (n-d) → a = b := by
  have hgap {r a e : ℕ} (hae : a < e) (hen : e < n)
      (hr₁ : r ∣ n-a) (hr₂ : r ∣ n-e) : r ≤ e := by
    have hdv := Nat.dvd_sub hr₁ hr₂
    rw [show n-a-(n-e)=e-a by omega] at hdv
    exact (Nat.le_of_dvd (by omega) hdv).trans (Nat.sub_le _ _)
  have hbmem : n-b ∈ S := by
    apply hG.2.2 (n-b) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    · intro _
      by_contra h
      obtain ⟨r, hr, hrb, hrn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      by_cases heq : r = p
      · exact hpn (heq ▸ hrn)
      · have hdv := Nat.dvd_sub hrn hrb
        rw [show n-(n-b)=b by omega] at hdv
        exact (not_lt_of_ge (Nat.le_of_dvd hb₀ hdv)) (hlarge r hr hrb heq)
    · intro x hx hxb
      have hxi := Finset.mem_Ico.mp (hG.1.1 hx)
      let a := n-x
      have ha₀ : 0 < a := by dsimp [a]; omega
      have hab : a < b := by dsimp [a]; omega
      have hax : n-a=x := by dsimp [a]; omega
      by_contra h
      obtain ⟨r, hr, hrb, hrx⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      rw [← hax] at hrx
      by_cases heq : r = p
      · subst r
        apply hearly a ha₀ hab hrx
        rw [hax]
        exact hG.2.1 x hx rfl
      · exact (not_lt_of_ge (hgap hab hbn hrx hrb)) (hlarge r hr hrb heq)
  have hdnot : n-d ∉ S := by
    intro hdmem
    have hc : Nat.Coprime (n-b) (n-d) := hG.1.2 hbmem hdmem (by omega)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpown,hpd⟩) hc
  refine ⟨hbmem, hdnot, ?_⟩
  intro a had hamem hac
  obtain ⟨r, hr, hra, hrd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hac
  have heq : r = p := by
    by_contra h
    exact (not_lt_of_ge (hgap had hdn hra hrd)) (hrow r hr hrd h)
  subst r
  by_contra hne
  have hc : Nat.Coprime (n-a) (n-b) := hG.1.2 hamem hbmem (by omega)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hra,hpown⟩) hc

/-- The same owner can geometrically hit two adjacent bands. The translates
are factored to permit checking them against an actual greedy endpoint. -/
theorem sharp_example :
    touches 4 17 1 ∧ touches 4 17 2 ∧
    137566 - 17 = 263*523 ∧ 137566 - 64715 = 263*277 ∧
    137566 - 66293 = 263*271 ∧
    Nat.Prime 263 ∧ Nat.Prime 523 ∧ Nat.Prime 277 ∧ Nat.Prime 271 ∧
    64715 < 263^2 ∧ 66293 < 263^2 := by
  refine ⟨⟨64715, ?_, by norm_num, by norm_num⟩,
    ⟨66293, ?_, by norm_num, by norm_num⟩, ?_⟩
  · norm_num [band, cut]
  · constructor
    · norm_num [cut]
    · have h : 66293 < (2:ℕ)^17 := by norm_num
      have h' : (2:ℕ)^17 ≤ cut 4 (2+1) := by
        unfold cut
        exact Nat.pow_le_pow_right (by decide) (by decide)
      exact h.trans_le h'
  · norm_num
end Erdos460PowerBands

#print axioms Erdos460PowerBands.cut_step
#print axioms Erdos460PowerBands.no_skip
#print axioms Erdos460PowerBands.combine_local_budgets
#print axioms Erdos460PowerBands.sharp_example

#print axioms Erdos460PowerBands.aggregate_late_demands

#print axioms Erdos460PowerBands.aggregate_candidate_mass

#print axioms Erdos460PowerBands.unique_blocker_star
