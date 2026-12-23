module
public import ResidueBands

@[expose] public section
namespace Erdos460.CofactorSieve
open Finset ResidueBands ProblemSpec

/-- Test the quotient immediately below floor(n/p). A cutoff of p-1
keeps the least prime once, including when its square divides the translate. -/
def screen (n L : ℕ) (z : ℕ → ℕ) :=
  (Ioc L (2*L)).filter fun p => p.Prime ∧ 2 ≤ n/p ∧ p + n%p ≤ 2*L ∧
    ∀ d < z p + 1, d.Prime → ¬ d ∣ n/p - 1

def lost (n L : ℕ) := candidates n L \ free n L

private theorem cand {n L m : ℕ} (hm : m ∈ Ico 1 n) :
    m ∈ candidates n L ↔ L < n-m ∧ n-m ≤ 2*L ∧
      ∀ d < L+1, d.Prime → ¬ d ∣ m := by
  have e : ∀ d : ℕ, (n-m) % d = n % d ↔ d ∣ m := by
    intro d
    change (n-m ≡ n [MOD d]) ↔ _
    rw [Nat.modEq_iff_dvd' (by omega), Nat.sub_sub_self (mem_Ico.mp hm).2.le]
  simp only [candidates, mem_filter, hm, true_and, ne_eq, e]

private theorem forward {n L m : ℕ} (hl : 2 ≤ L) (h : m ∈ lost n L) :
    m.minFac ∈ screen n L (fun p => p-1) ∧ m = m.minFac * (n/m.minFac - 1) := by
  classical
  obtain ⟨hc,hf⟩ := mem_sdiff.mp h
  have hi := (mem_filter.mp hc).1
  obtain ⟨h1,h2,hs⟩ := (cand hi).mp hc
  rw [exact_band n L hl] at hf
  have hb : ¬ Rough m (n-m) := fun r =>
    hf (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,r⟩,h1,h2⟩)
  have hp := Nat.minFac_prime (show m ≠ 1 from fun e => hb (.inl e))
  have hd := Nat.minFac_dvd m
  have hlt : L < m.minFac := by
    by_contra! hle
    exact hs _ (by omega) hp hd
  have ha : m.minFac ≤ n-m := by
    by_contra! ht
    exact hb (.inr fun p hq d => ht.trans_le (Nat.minFac_le_of_dvd hq.two_le d))
  obtain ⟨k,hk⟩ := hd
  obtain ⟨hpos,hmn⟩ := mem_Ico.mp hi
  have hk0 : 0 < k := by
    by_contra! hz
    rw [show k = 0 by omega, mul_zero] at hk
    omega
  have en : n = (n-m-m.minFac) + m.minFac * (k+1) := by rw [Nat.mul_add, mul_one]; omega
  have eq : n/m.minFac = k+1 := by
    conv_lhs => rw [en, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have er : n%m.minFac = n-m-m.minFac := by
    conv_lhs => rw [en, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [eq, Nat.add_sub_cancel]
  refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt,by omega⟩,hp,by omega,by omega,?_⟩,hk⟩
  intro d hd' hprime hdk
  change d < m.minFac - 1 + 1 at hd'
  rw [eq, Nat.add_sub_cancel] at hdk
  have dvd : d ∣ m := by rw [hk]; exact dvd_mul_of_dvd_right hdk _
  have := Nat.minFac_le_of_dvd hprime.two_le dvd
  omega

private theorem backward {n L p : ℕ} (hl : 2 ≤ L)
    (h : p ∈ screen n L (fun p => p-1)) :
    ∃ m ∈ lost n L, m.minFac = p := by
  classical
  obtain ⟨hi,hp,hq,ha,hs⟩ := mem_filter.mp h
  have hlt := (mem_Ioc.mp hi).1
  let m := p * (n/p-1)
  have hm : 0 < m := Nat.mul_pos hp.pos (by omega)
  have he : n = m + (p+n%p) := by
    have e := Nat.mod_add_div n p
    have e' : p * (n/p) = m+p := by
      unfold m
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hmn : m ∈ Ico 1 n := mem_Ico.mpr ⟨hm,by omega⟩
  have hd : p ∣ m := dvd_mul_right _ _
  have hn : m ≠ 1 := fun e => hp.not_dvd_one (e ▸ hd)
  have hmin : m.minFac = p := by
    have hu := Nat.minFac_le_of_dvd hp.two_le hd
    by_contra hne
    have hr := Nat.minFac_prime hn
    rcases hr.dvd_mul.mp (show m.minFac ∣ p * (n/p-1) from Nat.minFac_dvd m) with h | h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
    · exact hs _ (by change m.minFac < p-1+1; omega) hr h
  refine ⟨m, mem_sdiff.mpr ⟨(cand hmn).2 ⟨by omega,by omega,?_⟩,?_⟩, hmin⟩
  · intro d hd' hprime hdm
    have := Nat.minFac_le_of_dvd hprime.two_le hdm
    omega
  · rw [exact_band n L hl]
    intro hf
    have hr : Rough m (n-m) := (mem_filter.mp (mem_filter.mp hf).1).2
    have := hr.resolve_left hn p hp hd
    omega

theorem exact_loss (n L : ℕ) (hl : 2 ≤ L) :
    (lost n L).card = (screen n L (fun p => p-1)).card := by
  apply card_bij (fun m _ => m.minFac)
  · exact fun _ hm => (forward hl hm).1
  · intro x hx y hy he
    exact (forward hl hx).2.trans ((congrArg (fun p => p * (n/p-1)) he).trans
      (forward hl hy).2.symm)
  · intro p hp
    obtain ⟨m, hm, he⟩ := backward hl hp
    exact ⟨m, hm, he⟩

/-- Truncated subtraction keeps the lower estimate useful even when
a coarse screen charges more primes than there are candidates. -/
def remaining (n L : ℕ) (z : ℕ → ℕ) :=
  (candidates n L).card - (screen n L z).card

theorem exact_remaining (n L : ℕ) (hl : 2 ≤ L) :
    remaining n L (fun p => p-1) = (free n L).card := by
  unfold remaining
  rw [← exact_loss n L hl, lost, card_sdiff_of_subset (show free n L ⊆ candidates n L from
    sdiff_subset)]
  have h := card_le_card (show free n L ⊆ candidates n L from sdiff_subset)
  omega

theorem mono (n L : ℕ) {z w : ℕ → ℕ}
    (h : ∀ p ∈ Ioc L (2*L), z p ≤ w p) : remaining n L z ≤ remaining n L w := by
  have sub : screen n L w ⊆ screen n L z := by
    intro p hp
    obtain ⟨hi,hp,hq,ha,hs⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hi,hp,hq,ha,?_⟩
    intro d hd
    exact hs d (by have := h p hi; omega)
  exact Nat.sub_le_sub_left (card_le_card sub) _

noncomputable def estimate (n : ℕ) (z : ℕ → ℕ → ℕ) : ℝ :=
  ∑ i ∈ range (Nat.log 2 n),
    let L := (2:ℕ)^(i+1)
    (remaining n L (z L) : ℝ) / L

/-- Any two screens bracketing the least-prime test give certified
bounds at the same endpoint. -/
theorem squeeze (n : ℕ) (z w : ℕ → ℕ → ℕ)
    (h : ∀ L ≥ 2, ∀ p ∈ Ioc L (2*L), z L p ≤ p-1 ∧ p-1 ≤ w L p) :
    estimate n z ≤ score n ∧ score n ≤ estimate n w := by
  have aux (i : ℕ) :
      let L := (2:ℕ)^(i+1)
      remaining n L (z L) ≤ (free n L).card ∧ (free n L).card ≤ remaining n L (w L) := by
    let L := (2:ℕ)^(i+1)
    have hl : 2 ≤ L := by
      unfold L
      rw [pow_succ]
      have : 0 < (2:ℕ)^i := by positivity
      omega
    change remaining n L (z L) ≤ (free n L).card ∧ (free n L).card ≤ remaining n L (w L)
    rw [← exact_remaining n L hl]
    exact ⟨mono n L fun p hp => (h L hl p hp).1, mono n L fun p hp => (h L hl p hp).2⟩
  unfold estimate score density
  constructor
  · exact sum_le_sum fun i _ => div_le_div_of_nonneg_right (Nat.cast_le.mpr (aux i).1)
      (Nat.cast_nonneg _)
  · exact sum_le_sum fun i _ => div_le_div_of_nonneg_right (Nat.cast_le.mpr (aux i).2)
      (Nat.cast_nonneg _)

theorem uniform (n : ℕ) :
    estimate n (fun L _ => L) ≤ 2 * forcedWeight n ∧
    forcedWeight n ≤ estimate n (fun L _ => 2*L) + 2 := by
  obtain ⟨a,b⟩ := squeeze n (fun L _ => L) (fun L _ => 2*L)
    (by intro L _ p hp; have := mem_Ioc.mp hp; omega)
  exact ⟨a.trans (sandwich n).1, (sandwich n).2.trans (by linarith)⟩

-- At 42 both 5 and 7 hit 35. Only 5 owns it.
example : screen 42 4 (fun _ => 4) = {5,7} ∧
    screen 42 4 (fun p => p-1) = {5} ∧ screen 42 4 (fun _ => 8) = ∅ := by decide
-- The square 25 is owned by 5. Testing through 5 would lose it.
example : 5 ∈ screen 30 4 (fun p => p-1) ∧ 5 ∉ screen 30 4 id := by decide

/-- All possible prime witnesses for a test set, with only the common
cutoff L on the cofactor. A prime points to just one translate. -/
def neighbors (n L : ℕ) (S : Finset ℕ) :=
  (screen n L (fun _ => L)).filter fun p => p * (n/p-1) ∈ S

/-- Every lost subfamily injects into its own arithmetic neighborhood. -/
theorem local_expansion (n L : ℕ) (hl : 2 ≤ L) {S : Finset ℕ}
    (hs : S ⊆ candidates n L) :
    S.card - (neighbors n L S).card ≤ (free n L).card := by
  have h (m : ℕ) (hm : m ∈ S \ free n L) : m ∈ lost n L :=
    mem_sdiff.mpr ⟨hs (mem_sdiff.mp hm).1, (mem_sdiff.mp hm).2⟩
  have bound : (S \ free n L).card ≤ (neighbors n L S).card := by
    apply card_le_card_of_injOn Nat.minFac
    · intro m hm
      obtain ⟨hp,he⟩ := forward hl (h m hm)
      obtain ⟨hi,pr,hq,ha,hz⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,pr,hq,ha,?_⟩, ?_⟩
      · intro d hd
        exact hz d (by
          change d < L + 1 at hd
          change d < m.minFac - 1 + 1
          have := (mem_Ioc.mp hi).1
          omega)
      · rw [← he]
        exact (mem_sdiff.mp hm).1
    · intro x hx y hy he
      exact (forward hl (h x hx)).2.trans ((congrArg (fun p => p * (n/p-1)) he).trans
        (forward hl (h y hy)).2.symm)
  have hu := card_le_card (show S ⊆ (S \ free n L) ∪ free n L by
    intro m hm
    by_cases hf : m ∈ free n L
    · exact mem_union_right _ hf
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hm,hf⟩))
  have := card_union_le (S \ free n L) (free n L)
  omega

/-- Normalized shortage of witnesses for an arbitrary test set. -/
noncomputable def shortage (n j : ℕ) (S : Finset ℕ) : ℝ :=
  let L := (2:ℕ)^(j+1)
  ((S.card - (neighbors n L S).card : ℕ) : ℝ) / L

/-- Fractional packing of possibly overlapping blocks of dyadic indices. -/
def Packed (n : ℕ) (I : Finset ℕ) (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ j ∈ range (Nat.log 2 n), (∀ i ∈ I, 0 ≤ A i j) ∧ (∑ i ∈ I, A i j) ≤ 1

/-- One common row works simultaneously against every choice of subfamilies.
The adversary may choose them after seeing the row. -/
theorem inverse (n : ℕ) (C : ℝ) (hb : forcedWeight n ≤ C)
    (I : Finset ℕ) (A : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (pack : Packed n I A) (hw : 2*C < ∑ i ∈ I, w i) :
    ∃ i ∈ I, ∀ S : ℕ → Finset ℕ,
      (∀ j ∈ range (Nat.log 2 n), S j ⊆ candidates n (2^(j+1))) →
      (∑ j ∈ range (Nat.log 2 n), A i j * shortage n j (S j)) < w i := by
  let d := fun j : ℕ => density n (2^(j+1))
  let J := range (Nat.log 2 n)
  have total : (∑ i ∈ I, ∑ j ∈ J, A i j * d j) ≤ 2*C := by
    rw [sum_comm]
    refine le_trans (b := score n) ?_ ((sandwich n).1.trans (by linarith))
    apply sum_le_sum
    intro j hj
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by unfold d density; positivity) (pack j hj).2
  have row : ∃ i ∈ I, (∑ j ∈ J, A i j * d j) < w i := by
    by_contra! h
    exact hw.not_ge ((sum_le_sum h).trans total)
  obtain ⟨i,hi,hrow⟩ := row
  refine ⟨i,hi,fun S hs => lt_of_le_of_lt (sum_le_sum ?_) hrow⟩
  intro j hj
  apply mul_le_mul_of_nonneg_left _ ((pack j hj).1 i hi)
  have hl : 2 ≤ (2:ℕ)^(j+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^j := by positivity
    omega
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (local_expansion n _ hl (hs j hj)))
    (Nat.cast_nonneg _)

/-- The local inequality is sharp. No screen prime can point into the
surviving set. This also checks the direction of the arithmetic projection. -/
theorem free_neighbors (n L : ℕ) (hl : 2 ≤ L) :
    neighbors n L (free n L) = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hg,hf⟩ := mem_filter.mp hp
  obtain ⟨_,pr,hq,_,_⟩ := mem_filter.mp hg
  let m := p * (n/p-1)
  have he : n = m + (p+n%p) := by
    have e := Nat.mod_add_div n p
    have e' : p * (n/p) = m+p := by
      unfold m
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  rw [exact_band n L hl] at hf
  have hr : Rough m (n-m) := (mem_filter.mp (mem_filter.mp hf).1).2
  have hd : p ∣ m := dvd_mul_right _ _
  have hn : m ≠ 1 := fun e => pr.not_dvd_one (e ▸ hd)
  have := hr.resolve_left hn p pr hd
  omega

/-- The full band can hide all the slack. Isolating the residue class
m = 1 mod 4 exposes a shortage of one. -/
example : remaining 42 4 (fun _ => 4) = 0 ∧
    (candidates 42 4).filter (fun m => m % 4 = 1) = {37} ∧
    neighbors 42 4 {37} = ∅ := by decide

/-- At one arbitrarily late bad endpoint all packings must fail together. -/
theorem bad_endpoint (b : Bool) (h : ¬ RoughDiverges b) :
    ∃ C : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      ∀ (I : Finset ℕ) (A : ℕ → ℕ → ℝ) (w : ℕ → ℝ),
        Packed n I A → 2*C < ∑ i ∈ I, w i →
        ∃ i ∈ I, ∀ S : ℕ → Finset ℕ,
          (∀ j ∈ range (Nat.log 2 n), S j ⊆ candidates n (2^(j+1))) →
          (∑ j ∈ range (Nat.log 2 n), A i j * shortage n j (S j)) < w i := by
  obtain ⟨C,hC⟩ := (not_diverges_iff_bounded b (fun n _ => forcedWeight n)).mp h
  refine ⟨C,fun N => ?_⟩
  obtain ⟨n,hn,_,_,hb⟩ := hC N
  exact ⟨n,hn,inverse n C hb⟩

/-- A positive certificate can select a different arithmetic test in each row. -/
theorem divergence_of_packing (b : Bool)
    (supply : ∀ B : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ (I : Finset ℕ) (A : ℕ → ℕ → ℝ) (w : ℕ → ℝ),
        Packed n I A ∧ B < ∑ i ∈ I, w i ∧
        ∀ i ∈ I, ∃ S : ℕ → Finset ℕ,
          (∀ j ∈ range (Nat.log 2 n), S j ⊆ candidates n (2^(j+1))) ∧
          w i ≤ ∑ j ∈ range (Nat.log 2 n), A i j * shortage n j (S j)) :
    RoughDiverges b := by
  by_contra h
  obtain ⟨C,hC⟩ := bad_endpoint b h
  obtain ⟨N,hN⟩ := supply (2*C)
  obtain ⟨n,hn,fail⟩ := hC N
  obtain ⟨I,A,w,hp,hw,good⟩ := hN n hn
  obtain ⟨i,hi,low⟩ := fail I A w hp hw
  obtain ⟨S,hs,high⟩ := good i hi
  exact (low S hs).not_ge high

/-- A bad endpoint has simultaneous near-saturation on a translate of
any finite pattern once the available starting indices carry enough
harmonic weight. The starts and the pattern may depend on n. -/
theorem pattern (n : ℕ) (C ε : ℝ) (hb : forcedWeight n ≤ C)
    (I T : Finset ℕ)
    (fit : ∀ i ∈ I, ∀ t ∈ T, i+t < Nat.log 2 n)
    (budget : T.card * (2*C) < ∑ i ∈ I, ε / ((i:ℝ)+1)) :
    ∃ i ∈ I, ∀ t ∈ T, ∀ S ⊆ candidates n (2^(i+t+1)),
      shortage n (i+t) S < ε / ((i:ℝ)+1) := by
  let d := fun j : ℕ => density n (2^(j+1))
  have nonneg (j : ℕ) : 0 ≤ d j := by unfold d density; positivity
  have col (t : ℕ) (ht : t ∈ T) : (∑ i ∈ I, d (i+t)) ≤ 2*C := by
    have sub : I.image (fun i => i+t) ⊆ range (Nat.log 2 n) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (fit i hi t ht)
    have inj : Set.InjOn (fun i => i+t) (I : Set ℕ) :=
      fun _ _ _ _ e => Nat.add_right_cancel e
    have h : (∑ j ∈ I.image (fun i => i+t), d j) ≤ score n :=
      sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nonneg j)
    rw [sum_image inj] at h
    exact h.trans ((sandwich n).1.trans (by linarith))
  have total : (∑ i ∈ I, ∑ t ∈ T, d (i+t)) ≤ T.card * (2*C) := by
    rw [sum_comm]
    simpa using (sum_le_sum col : (∑ t ∈ T, ∑ i ∈ I, d (i+t)) ≤ ∑ _t ∈ T, 2*C)
  have row : ∃ i ∈ I, (∑ t ∈ T, d (i+t)) < ε / ((i:ℝ)+1) := by
    by_contra! h
    exact budget.not_ge ((sum_le_sum h).trans total)
  obtain ⟨i,hi,hr⟩ := row
  refine ⟨i,hi,fun t ht S hs => ?_⟩
  have hl : 2 ≤ (2:ℕ)^(i+t+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^(i+t) := by positivity
    omega
  have h : shortage n (i+t) S ≤ d (i+t) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (local_expansion n _ hl hs)) (Nat.cast_nonneg _)
  exact (h.trans (single_le_sum (f := fun u => d (i+u)) (fun u _ => nonneg _) ht)).trans_lt hr

end Erdos460.CofactorSieve
#print axioms Erdos460.CofactorSieve.exact_loss
#print axioms Erdos460.CofactorSieve.exact_remaining
#print axioms Erdos460.CofactorSieve.squeeze
#print axioms Erdos460.CofactorSieve.uniform
#print axioms Erdos460.CofactorSieve.local_expansion
#print axioms Erdos460.CofactorSieve.inverse
#print axioms Erdos460.CofactorSieve.free_neighbors
#print axioms Erdos460.CofactorSieve.bad_endpoint
#print axioms Erdos460.CofactorSieve.divergence_of_packing
#print axioms Erdos460.CofactorSieve.pattern
