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

end Erdos460.CofactorSieve
#print axioms Erdos460.CofactorSieve.exact_loss
#print axioms Erdos460.CofactorSieve.exact_remaining
#print axioms Erdos460.CofactorSieve.squeeze
#print axioms Erdos460.CofactorSieve.uniform
