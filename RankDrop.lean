module
public import Oscillation
public import ProblemSpec

@[expose] public section

/-! Unbounded one-step losses for Erdős 460(iii), even above any fixed
factorization rank. Rank counts prime factors with multiplicity.
We prescribe simultaneous prime-power congruences at the arrival endpoint.
Only the divergence of the odd prime reciprocals is taken from Oscillation. -/

open Finset
namespace Erdos460.RankDrop

noncomputable def band (k n : ℕ) : Finset ℕ :=
  (roughSet n).filter fun m => k ≤ m.primeFactorsList.length

private theorem step (k n : ℕ) (S : Finset ℕ)
    (hs : S ⊆ band k n) (hd : ∀ m ∈ S, m ∉ band k (n+1)) :
    weight n S + weight (n+1) (band k (n+1)) ≤ weight n (band k n) + 1 := by
  classical
  let T := (band k (n+1)).erase n
  have ht : T ⊆ band k n \ S := by
    intro m hm
    obtain ⟨hne, hb⟩ := mem_erase.mp hm
    obtain ⟨hr, hk⟩ := mem_filter.mp hb
    obtain ⟨hi, hrough⟩ := mem_filter.mp hr
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr
      ⟨hl, by omega⟩, ?_⟩, hk⟩, fun h => hd m h hb⟩
    rcases hrough with h | h
    · exact Or.inl h
    · exact Or.inr fun p hp hdv => lt_of_le_of_lt (by omega) (h p hp hdv)
  have ht' : weight (n+1) T ≤ weight n (band k n \ S) := by
    unfold weight
    refine le_trans (b := ∑ m ∈ T, 1 / ((n-m : ℕ) : ℝ)) ?_
      (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro m hm
    have h := (mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_sdiff.mp (ht hm)).1).1).1).2
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0 < n-m by omega)
    · exact_mod_cast (show n-m ≤ n+1-m by omega)
  have hn : weight (n+1) (band k (n+1)) ≤ 1 + weight (n+1) T := by
    have hu : band k (n+1) ⊆ insert n T := by
      intro m hm
      by_cases he : m = n
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨he, hm⟩))
    unfold weight
    refine le_trans (b := ∑ m ∈ insert n T, 1 / ((n+1-m : ℕ) : ℝ))
      (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)) ?_
    rw [sum_insert (show n ∉ T by simp [T])]
    simp
  have he : weight n (band k n \ S) + weight n S = weight n (band k n) :=
    sum_sdiff hs
  linarith

private theorem simultaneous (y k B : ℕ) :
    ∃ N > B, ∀ p : ℕ, p.Prime → p ≤ y → p^(k+1) ∣ N-p ∧ p ∣ N := by
  let P := (Icc 2 y).filter Nat.Prime
  let f := fun p : ℕ => p^(k+1)
  have hpos : ∀ p ∈ P, 0 < f p :=
    fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset (fun p : ℕ => p) f P
    (fun p hp => (hpos p hp).ne') (by
      intro p hp q hq hne
      exact ((Nat.coprime_primes (mem_filter.mp hp).2
        (mem_filter.mp hq).2).mpr hne).pow _ _)
  let D := ∏ p ∈ P, f p
  have hD : 0 < D := prod_pos hpos
  let N := x + D * (B+y+1)
  have hN : B+y < N := by
    have := Nat.mul_le_mul_right (B+y+1) (show 1 ≤ D from hD)
    unfold N
    omega
  refine ⟨N, by omega, ?_⟩
  intro p hp hpy
  have hm : p ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hpy⟩, hp⟩
  have hd : f p ∣ D := dvd_prod_of_mem f hm
  have hz : D * (B+y+1) ≡ 0 [MOD f p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd _)
  have he : N ≡ p [MOD f p] := by
    simpa only [N, add_zero] using (hx p hm).add hz
  have hdiv := (Nat.modEq_iff_dvd' (show p ≤ N by omega)).mp he.symm
  refine ⟨hdiv, ?_⟩
  have hh : p ∣ N-p := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hdiv
  simpa only [Nat.sub_add_cancel (show p ≤ N by omega)] using dvd_add hh (dvd_refl p)

private theorem drop_of (C : ℝ) (k y N : ℕ)
    (hy : C+1 < ∑ p ∈ (Icc 3 y).filter Nat.Prime, 1 / (p : ℝ))
    (hN : y+2 < N)
    (hdiv : ∀ p : ℕ, p.Prime → p ≤ y → p^(k+1) ∣ N-p ∧ p ∣ N) :
    ∀ j ≤ k, C + weight N (band j N) < weight (N-1) (band j (N-1)) := by
  classical
  let P := (Icc 3 y).filter Nat.Prime
  let S := P.image fun p => N-p
  have bounds : ∀ p ∈ P, 3 ≤ p ∧ p ≤ y :=
    fun _ hp => mem_Icc.mp (mem_filter.mp hp).1
  have hmass : C+1 < weight (N-1) S := by
    unfold weight S
    rw [sum_image (by
      intro p hp q hq he
      have hbp := bounds p hp
      have hbq := bounds q hq
      change N-p = N-q at he
      omega)]
    refine lt_of_lt_of_le hy (sum_le_sum ?_)
    intro p hp
    have hb := bounds p hp
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0 < N-1-(N-p) by omega)
    · exact_mod_cast (show N-1-(N-p) ≤ p by omega)
  intro j hj
  have hs : S ⊆ band j (N-1) := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    have hb := bounds p hp
    have hpr := (mem_filter.mp hp).2
    obtain ⟨hpow, hpn⟩ := hdiv p hpr hb.2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega), Or.inr ?_⟩, ?_⟩
    · intro q hq hqm
      by_contra hnot
      have hbad := le_of_not_gt hnot
      have hqn := (hdiv q hq (by omega)).2
      have hqp := Nat.dvd_sub hqn hqm
      rw [show N-(N-p) = p by omega] at hqp
      have := (hpr.dvd_iff_eq hq.ne_one).mp hqp
      omega
    · have hr := (Nat.primeFactorsList_sublist_of_dvd hpow (by omega)).length_le
      rw [hpr.primeFactorsList_pow, List.length_replicate] at hr
      omega
  have hd : ∀ m ∈ S, m ∉ band j N := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    have hb := bounds p hp
    have hpr := (mem_filter.mp hp).2
    intro h
    have hr := (mem_filter.mp (mem_filter.mp h).1).2
    rcases hr with he | hr
    · omega
    · have := hr p hpr (Nat.dvd_sub (hdiv p hpr hb.2).2 (dvd_refl p))
      omega
  have he : N-1+1 = N := by omega
  have ht := step j (N-1) S hs (by rw [he]; exact hd)
  rw [he] at ht
  linarith

/-- At arbitrarily late endpoints, all rank tails through k lose more
than C simultaneously. In particular j = 0 gives the full rough mass. -/
theorem simultaneous_drop (C : ℝ) (k B : ℕ) :
    ∃ n ≥ B, ∀ j ≤ k,
      C + weight (n+1) (band j (n+1)) < weight n (band j n) := by
  classical
  obtain ⟨y, hy⟩ := oddPrimeSum_unbounded (C+1)
  obtain ⟨N, hN, hdiv⟩ := simultaneous y k (B+y+2)
  refine ⟨N-1, by omega, ?_⟩
  rw [show N-1+1 = N by omega]
  exact drop_of C k y N hy (by omega) hdiv

theorem rough_drop (C : ℝ) (B : ℕ) :
    ∃ n ≥ B, C + weight (n+1) (roughSet (n+1)) < weight n (roughSet n) := by
  obtain ⟨n, hn, h⟩ := simultaneous_drop C 0 B
  exact ⟨n, hn, by simpa [band] using h 0 le_rfl⟩

/-- A single set of old translates survives the entire interval before M.
The lower bound is paid by primes strictly beyond the window and cutoff. -/
private theorem common_survivors (C : ℝ) (k D H B : ℕ) :
    ∃ M > B + H, (∀ p : ℕ, p.Prime → p ≤ H → p^(k+1) ∣ M-p ∧ p ∣ M) ∧
      ∃ S : Finset ℕ, ∀ t : ℕ, M-H ≤ t → t < M →
        (∀ m ∈ S, D < t-m) ∧ C < weight t S ∧ ∀ j ≤ k, S ⊆ band j t := by
  classical
  let T := (Icc 3 (D+H)).filter Nat.Prime
  obtain ⟨z, hz⟩ := oddPrimeSum_unbounded (C + ∑ p ∈ T, 1 / (p : ℝ))
  let y := z + D + H
  let P := (Icc 3 y).filter Nat.Prime
  have ht : T ⊆ P := by
    intro p hp
    obtain ⟨hi, hpr⟩ := mem_filter.mp hp
    have := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr (by unfold y; omega), hpr⟩
  have hsum : C < ∑ p ∈ P \ T, 1 / (p : ℝ) := by
    have hs : (Icc 3 z).filter Nat.Prime ⊆ P := by
      intro p hp
      obtain ⟨hi, hpr⟩ := mem_filter.mp hp
      have := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr (by unfold y; omega), hpr⟩
    have hc : C + (∑ p ∈ T, 1 / (p : ℝ)) < ∑ p ∈ P, 1 / (p : ℝ) :=
      lt_of_lt_of_le hz (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
    rw [← sum_sdiff ht] at hc
    linarith
  have bounds : ∀ p ∈ P \ T, D+H < p ∧ p ≤ y ∧ p.Prime := by
    intro p hp
    obtain ⟨hp', hn⟩ := mem_sdiff.mp hp
    obtain ⟨hi,hpr⟩ := mem_filter.mp hp'
    have hb := mem_Icc.mp hi
    exact ⟨lt_of_not_ge fun h => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hb.1,h⟩,hpr⟩), hb.2, hpr⟩
  obtain ⟨M,hM,hdiv⟩ := simultaneous y k (B+H+y+2)
  have hHy : H ≤ y := by unfold y; omega
  refine ⟨M, by omega, fun p hp h => hdiv p hp (h.trans hHy),
    (P \ T).image (fun p => M-p), ?_⟩
  intro t hlo hhi
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    have := bounds p hp
    omega
  · unfold weight
    rw [sum_image (by
      intro p hp q hq he
      have hbp := bounds p hp
      have hbq := bounds q hq
      change M-p = M-q at he
      omega)]
    refine lt_of_lt_of_le hsum (sum_le_sum ?_)
    intro p hp
    have := bounds p hp
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0 < t-(M-p) by omega)
    · exact_mod_cast (show t-(M-p) ≤ p by omega)
  · intro j hj m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,hu,hpr⟩ := bounds p hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega), Or.inr ?_⟩, ?_⟩
    · intro q hq hqm
      by_contra hnot
      have hbad := le_of_not_gt hnot
      have hqp := Nat.dvd_sub (hdiv q hq (by omega)).2 hqm
      rw [show M-(M-p) = p by omega] at hqp
      have := (hpr.dvd_iff_eq hq.ne_one).mp hqp
      omega
    · have hr := (Nat.primeFactorsList_sublist_of_dvd (hdiv p hpr hu).1 (by omega)).length_le
      rw [hpr.primeFactorsList_pow, List.length_replicate] at hr
      omega

/-- The spacing d depends only on the drop threshold and rank. In windows
of arbitrary length, drops recur at every positive multiple of d measured
backwards from the right endpoint. One common set stays above any prescribed
mass A throughout, even after deleting all offsets through D. -/
theorem recurring_drop_with_survivors (C : ℝ) (k : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ (A : ℝ) (D L B : ℕ), ∃ n ≥ B, ∃ S : Finset ℕ,
      (∀ t : ℕ, n ≤ t → t ≤ n+L →
        (∀ m ∈ S, D < t-m) ∧ A < weight t S ∧ ∀ j ≤ k, S ⊆ band j t) ∧
      (∀ t : ℕ, n < t → t ≤ n+L → d ∣ n+L+1-t →
        ∀ j ≤ k, C + weight t (band j t) < weight (t-1) (band j (t-1))) := by
  obtain ⟨y,hy⟩ := oddPrimeSum_unbounded (C+1)
  let d := y.factorial^(k+1)
  refine ⟨d, pow_pos (Nat.factorial_pos _) _, ?_⟩
  intro A D L B
  obtain ⟨M,hM,hdiv,S,hs⟩ := common_survivors A k D (L+1+y) (B+y+3)
  refine ⟨M-(L+1), by omega, S, ?_, ?_⟩
  · intro t hl hu
    exact hs t (by omega) (by omega)
  · intro t hl hu hd
    rw [show M-(L+1)+L+1 = M by omega] at hd
    apply drop_of C k y t hy (by omega)
    intro p hp hpy
    have hd' : p^(k+1) ∣ M-t :=
      dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpy) (k+1)) hd
    have hpow := Nat.dvd_sub (hdiv p hp (by omega)).1 hd'
    rw [show M-p-(M-t) = t-p by omega] at hpow
    have hpt := Nat.dvd_sub (hdiv p hp (by omega)).2
      (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hd')
    rw [show M-(M-t) = t by omega] at hpt
    exact ⟨hpow,hpt⟩

/-- A drop can end with arbitrarily large mass from old, high-rank terms. -/
theorem post_drop (C A : ℝ) (k D B : ℕ) :
    ∃ n ≥ B, ∃ S : Finset ℕ, (∀ m ∈ S, D+1 < n+1-m) ∧
      A < weight (n+1) S ∧ ∀ j ≤ k,
      S ⊆ band j n ∧ S ⊆ band j (n+1) ∧
      C + weight (n+1) (band j (n+1)) < weight n (band j n) := by
  obtain ⟨d,hd,h⟩ := recurring_drop_with_survivors C k
  obtain ⟨n,hn,S,hs,hdrop⟩ := h A (D+1) d B
  obtain ⟨hage,hmass,hafter⟩ := hs (n+1) (by omega) (by omega)
  have hbefore := (hs n le_rfl (by omega)).2.2
  have hstep := hdrop (n+1) (by omega) (by omega)
    (by rw [show n+d+1-(n+1) = d by omega])
  rw [show n+1-1 = n by omega] at hstep
  exact ⟨n,hn,S,hage,hmass,fun j hj => ⟨hbefore j hj,hafter j hj,hstep j hj⟩⟩

/-- In the unanchored scan the first translate plays the role of the anchor. -/
private theorem erase_top {t : ℕ} (ht : 0 < t) {A : Finset ℕ}
    (g : Greedy false (t+1) A) : Greedy true t (A.erase t) := by
  have htA : t ∈ A := by
    apply g.2.2 t (mem_Ico.mpr ⟨ht, by omega⟩) (by simp)
    intro m hm h
    have := (mem_Ico.mp (g.1.1 hm)).2
    omega
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro m hm
    obtain ⟨hne,ha⟩ := mem_erase.mp hm
    obtain ⟨hl,hu⟩ := mem_Ico.mp (g.1.1 ha)
    exact mem_Ico.mpr ⟨hl,by omega⟩
  · intro m hm l hl hne
    exact g.1.2 (mem_erase.mp hm).2 (mem_erase.mp hl).2 hne
  · intro m hm _
    exact g.1.2 (mem_erase.mp hm).2 htA (mem_erase.mp hm).1
  · intro m hm hc hall
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    refine mem_erase.mpr ⟨hu.ne, g.2.2 m (mem_Ico.mpr ⟨hl,by omega⟩) (by simp) ?_⟩
    intro l hla hml
    by_cases he : l = t
    · rw [he]
      exact hc rfl
    · exact hall l (mem_erase.mpr ⟨he,hla⟩) hml

/-- In the short interval around Q, only Q can interfere with Q-p.
Q itself is available exactly at the two effective endpoints Q and Q+1. -/
private theorem two_holes {Q p t : ℕ} (hp : p.Prime) (hQ : p+1 < Q)
    (lo : Q-p < t) (hi : t < Q+p)
    (hd : ∀ r : ℕ, r.Prime → r ≤ 2*p → r ∣ Q)
    {A : Finset ℕ} (g : Greedy true t A) :
    Q-p ∈ A ↔ t ≠ Q ∧ t ≠ Q+1 := by
  classical
  have hpQ := hd p hp (by omega)
  have hpm := Nat.dvd_sub hpQ (dvd_refl p)
  have ht : t-1 ∈ A := by
    refine rough_forced g ?_
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩, Or.inr ?_⟩
    intro r hr _
    have := hr.two_le
    omega
  constructor
  · intro hm
    have bad : ¬ (Q-p).Coprime Q :=
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpm,hpQ⟩
    constructor
    · intro he
      have hc := g.2.1 _ hm rfl
      rw [he] at hc
      exact bad hc
    · intro he
      rw [he,Nat.add_sub_cancel] at ht
      exact bad (g.1.2 hm ht (show Q-p ≠ Q by omega))
  · rintro ⟨hne,hne'⟩
    have hblock : Q ∉ A := by
      intro h
      have := (mem_Ico.mp (g.1.1 h)).2
      obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (show t-Q ≠ 1 by omega)
      have hle := Nat.le_of_dvd (show 0 < t-Q by omega) hrd
      have hrQ := hd r hr (by omega)
      have hrt : r ∣ t := by
        simpa only [Nat.sub_add_cancel (show Q ≤ t by omega)] using dvd_add hrd hrQ
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,hrQ,hrt⟩) (g.2.1 Q h rfl)
    have key (u : ℕ) (hu : Q-p < u) (hul : u ≤ t) (huQ : u ≠ Q) :
        (Q-p).Coprime u := by
      by_contra hc
      obtain ⟨r,hr,hrm,hru⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have gap := Nat.dvd_sub hru hrm
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hu) gap
      have hrp := Nat.dvd_sub (hd r hr (by omega)) hrm
      rw [Nat.sub_sub_self (show p ≤ Q by omega)] at hrp
      have := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      subst r
      by_cases h : u < Q
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hu) gap
        omega
      · have := Nat.le_of_dvd (show 0 < u-Q by omega) (Nat.dvd_sub hru hpQ)
        omega
    refine g.2.2 _ (mem_Ico.mpr ⟨by omega,lo⟩) (fun _ => key t lo le_rfl hne) ?_
    intro u hu hlt
    exact key u hlt (mem_Ico.mp (g.1.1 hu)).2.le (fun he => hblock (he ▸ hu))

/-- One fixed high-rank set disappears for exactly two consecutive
steps in either scan, with a one-step phase shift. Another disjoint
high-rank set remains rough throughout. Both masses exceed C at every
endpoint, even when measuring the excluded set. -/
theorem interrupted_return (C : ℝ) (k W B : ℕ) :
    ∃ Q > B+W+2, ∃ S T : Finset ℕ, Disjoint S T ∧
      ∀ t : ℕ, Q-W ≤ t → t ≤ Q+W →
      ∀ b : Bool,
        let n := t + (if b then 0 else 1)
        C < weight n S ∧ C < weight n T ∧ T ⊆ band k n ∧
        ∀ A : Finset ℕ, Greedy b n A → ∀ m ∈ S,
          k ≤ m.primeFactorsList.length ∧
          (m ∈ roughSet n ↔ n < Q) ∧
          (m ∈ A ↔ t ≠ Q ∧ t ≠ Q+1) := by
  classical
  let Tsmall := (Icc 3 (W+2)).filter Nat.Prime
  obtain ⟨z, hz⟩ := oddPrimeSum_unbounded (2*C + ∑ p ∈ Tsmall, 1 / (p : ℝ))
  let y := z + W + 2
  let P := (Icc 3 y).filter Nat.Prime
  have ht : Tsmall ⊆ P := by
    intro p hp
    obtain ⟨hi, hpr⟩ := mem_filter.mp hp
    have := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr (by unfold y; omega), hpr⟩
  have hsum : 2*C < ∑ p ∈ P \ Tsmall, 1 / (p : ℝ) := by
    have hs : (Icc 3 z).filter Nat.Prime ⊆ P := by
      intro p hp
      obtain ⟨hi, hpr⟩ := mem_filter.mp hp
      have := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr (by unfold y; omega), hpr⟩
    have hc : 2*C + (∑ p ∈ Tsmall, 1 / (p : ℝ)) < ∑ p ∈ P, 1 / (p : ℝ) :=
      lt_of_lt_of_le hz (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
    rw [← sum_sdiff ht] at hc
    linarith
  have bounds : ∀ p ∈ P \ Tsmall, W+2 < p ∧ p ≤ y ∧ p.Prime := by
    intro p hp
    obtain ⟨hp', hn⟩ := mem_sdiff.mp hp
    obtain ⟨hi,hpr⟩ := mem_filter.mp hp'
    have hb := mem_Icc.mp hi
    exact ⟨lt_of_not_ge fun h => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hb.1,h⟩,hpr⟩), hb.2, hpr⟩
  let L := (2*y).factorial^(k+1) * (W+2)
  have hL : W+2 ≤ L := Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _)
  obtain ⟨M,hM,hdiv,T,hT⟩ := common_survivors C k (y+W+2) (L+W+2*y) (B+2*y+W+3)
  let Q := M-L
  have hQ : B+2*y+W+3 < Q := by unfold Q; omega
  have hc (p : ℕ) (hp : p.Prime) (hl : p ≤ 2*y) :
      p^(k+1) ∣ Q-p ∧ p ∣ Q := by
    have hpl : p^(k+1) ∣ L :=
      dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hl) _) _
    obtain ⟨h1,h2⟩ := hdiv p hp (by omega)
    refine ⟨?_, Nat.dvd_sub h2 (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hpl)⟩
    rw [show Q-p = M-p-L by unfold Q; omega]
    exact Nat.dvd_sub h1 hpl
  let S := (P \ Tsmall).image fun p => Q-p
  have hw (n : ℕ) (hl : Q-W ≤ n) (hu : n ≤ Q+W+1) : C < weight n S := by
    have he : 2*C < 2 * weight n S := by
      unfold weight S
      rw [sum_image (by
        intro p hp q hq heq
        have hbp := bounds p hp
        have hbq := bounds q hq
        change Q-p = Q-q at heq
        omega), mul_sum]
      refine lt_of_lt_of_le hsum (sum_le_sum ?_)
      intro p hp
      obtain ⟨ha,hb,_⟩ := bounds p hp
      have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
      have hn' : (0 : ℝ) < ((n-(Q-p) : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n-(Q-p) by omega)
      rw [← mul_div_assoc, div_le_div_iff₀ hp' hn', mul_one, one_mul]
      exact_mod_cast (show n-(Q-p) ≤ 2*p by omega)
    linarith
  refine ⟨Q,by omega,S,T,?_,?_⟩
  · rw [Finset.disjoint_left]
    intro m hm ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    have := bounds p hp
    have hage := (hT Q (by unfold Q; omega) (by unfold Q; omega)).1 _ ht
    omega
  intro t hlo hhi b
  let n := t + (if b then 0 else 1)
  have hnl : Q-W ≤ n := by unfold n; split <;> omega
  have hnu : n ≤ Q+W+1 := by unfold n; split <;> omega
  obtain ⟨_,ht,hb⟩ := hT n (by unfold Q at hnl hnu; omega) (by unfold Q at hnl hnu; omega)
  refine ⟨hw n hnl hnu,ht,hb k le_rfl,?_⟩
  intro A g m hm
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨ha,hy,hpr⟩ := bounds p hp
  obtain ⟨hpow,hpQ⟩ := hc p hpr (by omega)
  refine ⟨?_,?_,?_⟩
  · have hr := (Nat.primeFactorsList_sublist_of_dvd hpow (by omega)).length_le
    rw [hpr.primeFactorsList_pow, List.length_replicate] at hr
    omega
  · change Q-p ∈ roughSet n ↔ n < Q
    constructor
    · intro hr
      rcases (mem_filter.mp hr).2 with he | he
      · omega
      · have := he p hpr (Nat.dvd_sub hpQ (dvd_refl p))
        omega
    · intro hn
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩, Or.inr ?_⟩
      intro r hr hm
      by_contra! hle
      have hrd := Nat.dvd_sub (hc r hr (by omega)).2 hm
      rw [Nat.sub_sub_self (show p ≤ Q by omega)] at hrd
      have := (Nat.prime_dvd_prime_iff_eq hr hpr).mp hrd
      omega
  · have aux (A' : Finset ℕ) (g' : Greedy true t A') :=
      two_holes hpr (show p+1 < Q by omega) (show Q-p < t by omega)
        (show t < Q+p by omega) (fun r hr hl => (hc r hr (by omega)).2) g'
    cases b
    · have hh := aux _ (erase_top (by omega : 0 < t) g)
      rw [mem_erase, and_iff_right (show Q-p ≠ t by omega)] at hh
      exact hh
    · exact aux A g

open ProblemSpec

private theorem age_cost (n : ℕ) (A : Finset ℕ) (ha : A ⊆ Ico 1 n) (hn : 0 < n) :
    weight n A ≤ weight (n+1) A + (1 - 1 / (n : ℝ)) := by
  let f := fun d : ℕ => 1 / (d : ℝ) - 1 / ((d+1 : ℕ) : ℝ)
  have hs : (∑ d ∈ Ioc 0 (n-1), f d) = 1 - 1 / (n : ℝ) := by
    have aux (k : ℕ) : (∑ d ∈ Ioc 0 k, f d) = 1 - 1 / ((k+1 : ℕ) : ℝ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_Ioc_succ_top (Nat.zero_le k), ih]
        unfold f
        ring
    simpa only [Nat.sub_add_cancel hn] using aux (n-1)
  have hi : Set.InjOn (fun m => n-m) (A : Set ℕ) := by
    intro m hm l hl h
    have hm' := (mem_Ico.mp (ha hm)).2
    have hl' := (mem_Ico.mp (ha hl)).2
    change n-m = n-l at h
    omega
  have hsub : A.image (fun m => n-m) ⊆ Ioc 0 (n-1) := by
    intro d hd
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨hl,hu⟩ := mem_Ico.mp (ha hm)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have he : weight n A - weight (n+1) A = ∑ d ∈ A.image (fun m => n-m), f d := by
    unfold weight
    rw [← sum_sub_distrib, sum_image hi]
    apply sum_congr rfl
    intro m hm
    have := (mem_Ico.mp (ha hm)).2
    unfold f
    rw [show n+1-m = n-m+1 by omega]
  rw [add_comm, ← sub_le_iff_le_add, he, ← hs]
  apply sum_le_sum_of_subset_of_nonneg hsub
  intro d hd _
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le
  · exact_mod_cast (mem_Ioc.mp hd).1
  · exact_mod_cast Nat.le_succ d

/-- At adjacent endpoints the two conventions differ by inserting the
top translate and ageing every other term by one. -/
theorem convention_balance {n : ℕ} {A B : Finset ℕ} (hn : 0 < n)
    (ga : Greedy true n A) (gb : Greedy false (n+1) B) :
    B = insert n A ∧ weight n A + 1 / (n : ℝ) ≤ weight (n+1) B ∧
    weight (n+1) B ≤ weight n A + 1 ∧
    (2 ≤ n → weight (n+1) B ≤ weight n A + 1/2) := by
  classical
  have htop : n ∈ B := by
    apply gb.2.2 n (mem_Ico.mpr ⟨hn,by omega⟩) (by simp)
    intro m hm h
    have := (mem_Ico.mp (gb.1.1 hm)).2
    omega
  have he : B = insert n A := by
    rw [greedy_unique ga (erase_top hn gb), insert_erase htop]
  have hnew : weight (n+1) B = 1 + weight (n+1) A := by
    have hna : n ∉ A := fun h => (lt_irrefl n) (mem_Ico.mp (ga.1.1 h)).2
    unfold weight
    rw [he, sum_insert hna, show n+1-n = 1 by omega]
    norm_num
  have mono (S : Finset ℕ) (hs : S ⊆ A) : weight (n+1) S ≤ weight n S := by
    unfold weight
    apply sum_le_sum
    intro m hm
    have := (mem_Ico.mp (ga.1.1 (hs hm))).2
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0 < n-m by omega)
    · exact_mod_cast (show n-m ≤ n+1-m by omega)
  refine ⟨he,by linarith [age_cost n A ga.1.1 hn],by linarith [mono A (Subset.refl A)],?_⟩
  intro h2
  have hm : n-1 ∈ A := by
    refine rough_forced ga ?_
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,Or.inr ?_⟩
    intro p hp _
    have := hp.two_le
    omega
  have hs : ({n-1} : Finset ℕ) ⊆ A := singleton_subset_iff.mpr hm
  have splitAt (t : ℕ) : weight t (A \ {n-1}) + weight t {n-1} = weight t A :=
    sum_sdiff hs
  have h1 : weight n {n-1} = 1 := by
    unfold weight
    rw [sum_singleton, show n-(n-1) = 1 by omega]
    norm_num
  have hh : weight (n+1) {n-1} = 1/2 := by
    unfold weight
    rw [sum_singleton, show n+1-(n-1) = 2 by omega]
    norm_num
  linarith [splitAt n,splitAt (n+1),mono (A \ {n-1}) sdiff_subset]

/-- No loss of generality in the initial-zero convention for full divergence. -/
theorem full_conventions_iff : FullDiverges true ↔ FullDiverges false := by
  constructor
  · intro h C
    obtain ⟨K,hK⟩ := h C
    refine ⟨K+2,?_⟩
    intro n hn B gb
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨A,ga⟩ := greedy_exists true m
    have ht := (convention_balance (by omega : 0 < m) ga gb).2.1
    linarith [hK m (by omega) A ga, show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
  · intro h C
    obtain ⟨K,hK⟩ := h (C+1)
    refine ⟨K+1,?_⟩
    intro n hn A ga
    obtain ⟨B,gb⟩ := greedy_exists false (n+1)
    linarith [(convention_balance (by omega : 0 < n) ga gb).2.2.1,
      hK (n+1) (by omega) B gb]

/-- Proper mass in the unanchored scan grows without bound exactly
when anchored proper mass plus the signed rough loss does. -/
theorem proper_loss_iff : ProperDiverges false ↔
    Diverges true (fun n A => properWeight n A + forcedWeight n - forcedWeight (n+1)) := by
  constructor
  · intro h C
    obtain ⟨K,hK⟩ := h (C+1)
    refine ⟨K+1,?_⟩
    intro n hn A ga
    obtain ⟨B,gb⟩ := greedy_exists false (n+1)
    linarith [full_split ga, full_split gb,
      (convention_balance (by omega : 0 < n) ga gb).2.2.1, hK (n+1) (by omega) B gb]
  · intro h C
    obtain ⟨K,hK⟩ := h C
    refine ⟨K+2,?_⟩
    intro n hn B gb
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨A,ga⟩ := greedy_exists true m
    have hl := hK m (by omega) A ga
    change C < properWeight m A + forcedWeight m - forcedWeight (m+1) at hl
    linarith [full_split ga, full_split gb,
      (convention_balance (by omega : 0 < m) ga gb).2.1,
      show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]

/-- Arbitrarily large redistribution while the entire sum changes by at most half. -/
theorem unbounded_redistribution (C : ℝ) (K : ℕ) :
    ∃ n ≥ K, ∀ A B : Finset ℕ, Greedy true n A → Greedy false (n+1) B →
      B = insert n A ∧ weight n A < weight (n+1) B ∧
      weight (n+1) B ≤ weight n A + 1/2 ∧
      C + forcedWeight (n+1) < forcedWeight n ∧
      C + properWeight n A < properWeight (n+1) B := by
  obtain ⟨n,hn,hd⟩ := rough_drop C (K+2)
  change C + forcedWeight (n+1) < forcedWeight n at hd
  refine ⟨n,by omega,?_⟩
  intro A B ga gb
  have hpos : 0 < n := by omega
  obtain ⟨he,hl,_,hu⟩ := convention_balance hpos ga gb
  have ht : weight n A < weight (n+1) B := by
    linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
  exact ⟨he,ht,hu (by omega),hd,by linarith [full_split ga,full_split gb]⟩

private theorem age_mono {n : ℕ} {A : Finset ℕ} (h : A ⊆ Ico 1 n) :
    weight (n+1) A ≤ weight n A := by
  unfold weight
  apply sum_le_sum
  intro m hm
  have := (mem_Ico.mp (h hm)).2
  apply one_div_le_one_div_of_le
  · exact_mod_cast (show 0 < n-m by omega)
  · exact_mod_cast (show n-m ≤ n+1-m by omega)

private theorem two_prices {n : ℕ} (hn : 3 ≤ n) :
    weight n {n-1,n-2} = 1 + 1/2 ∧ weight (n+1) {n-1,n-2} = 1/2 + 1/3 := by
  have h : n-1 ∉ ({n-2} : Finset ℕ) := by
    rw [mem_singleton]
    omega
  unfold weight
  rw [sum_insert h, sum_singleton, sum_insert h, sum_singleton,
    show n-(n-1) = 1 by omega, show n-(n-2) = 2 by omega,
    show n+1-(n-1) = 2 by omega, show n+1-(n-2) = 3 by omega]
  norm_num

/-- When n is even no rough translate matures at the next step. -/
theorem even_proper_set {n : ℕ} {A B : Finset ℕ} (hn : 0 < n) (he : 2 ∣ n)
    (ga : Greedy true n A) (gb : Greedy false (n+1) B) :
    B \ roughSet (n+1) = A \ roughSet n := by
  classical
  have hb := (convention_balance hn ga gb).1
  ext m
  constructor
  · intro hm
    obtain ⟨hm,hr⟩ := mem_sdiff.mp hm
    rw [hb] at hm
    rcases mem_insert.mp hm with h | h
    · subst m
      exfalso
      apply hr
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hn,by omega⟩,Or.inr ?_⟩
      intro p hp _
      have := hp.two_le
      omega
    refine mem_sdiff.mpr ⟨h,?_⟩
    intro hold
    apply hr
    obtain ⟨hi,ho⟩ := mem_filter.mp hold
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,by omega⟩,?_⟩
    rcases ho with h1 | h1
    · exact Or.inl h1
    right
    intro p hp hpm
    have hlt := h1 p hp hpm
    by_contra! hle
    have hodd : ¬ 2 ∣ m := fun hd =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,hd,he⟩) (ga.2.1 m h rfl)
    have hp2 : 2 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hp2
    exact hodd (by rw [this]; exact hpm)
  · intro hm
    obtain ⟨hm,hr⟩ := mem_sdiff.mp hm
    refine mem_sdiff.mpr ⟨by rw [hb]; exact mem_insert_of_mem hm,?_⟩
    intro hnew
    apply hr
    refine mem_filter.mpr ⟨ga.1.1 hm,?_⟩
    rcases (mem_filter.mp hnew).2 with h | h
    · exact Or.inl h
    · exact Or.inr fun p hp hd => lt_of_le_of_lt (by omega) (h p hp hd)

/-- Odd endpoints gain at least 1/6 plus the finite endpoint correction in
proper mass, while total growth is at most 1/3. -/
theorem odd_redistribution {n : ℕ} {A B : Finset ℕ} (hn : 3 ≤ n) (ho : ¬ 2 ∣ n)
    (ga : Greedy true n A) (gb : Greedy false (n+1) B) :
    properWeight n A + 1/6 + 1/(n : ℝ) ≤ properWeight (n+1) B ∧
    weight (n+1) B ≤ weight n A + 1/3 := by
  classical
  let S : Finset ℕ := {n-1,n-2}
  have hs : S ⊆ roughSet n := by
    intro m hm
    have he : m = n-1 ∨ m = n-2 := by
      rw [show S = ({n-1,n-2} : Finset ℕ) from rfl,mem_insert,mem_singleton] at hm
      exact hm
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,Or.inr ?_⟩
    intro p hp hd
    have := hp.two_le
    by_contra! hle
    have hp2 : p = 2 := by omega
    rw [hp2] at hd
    omega
  have hsa : S ⊆ A := hs.trans (rough_forced ga)
  have top : n ∉ A := fun h => (lt_irrefl n) (mem_Ico.mp (ga.1.1 h)).2
  have hnew : weight (n+1) B = 1 + weight (n+1) A := by
    rw [(convention_balance (by omega) ga gb).1]
    unfold weight
    rw [sum_insert top, show n+1-n = 1 by omega]
    norm_num
  obtain ⟨h1,h2⟩ := two_prices hn
  change weight n S = _ at h1
  change weight (n+1) S = _ at h2
  have hsum (t : ℕ) : weight t (A \ S) + weight t S = weight t A := sum_sdiff hsa
  constructor
  · let P := A \ roughSet n
    have hdis : Disjoint P S := by
      rw [disjoint_left]
      exact fun _ hm h => (mem_sdiff.mp hm).2 (hs h)
    have hp : P ∪ S ⊆ Ico 1 n := union_subset
      ((fun _ hx => ga.1.1 (mem_sdiff.mp hx).1)) (hsa.trans ga.1.1)
    have hu (t : ℕ) : weight t (P ∪ S) = weight t P + weight t S :=
      sum_union hdis
    have hne : n-1 ∉ P := fun h => (mem_sdiff.mp h).2 (hs (by simp [S]))
    have hsub : insert (n-1) P ⊆ B \ roughSet (n+1) := by
      intro m hm
      rcases mem_insert.mp hm with he | h
      · subst m
        refine mem_sdiff.mpr ⟨?_,?_⟩
        · rw [(convention_balance (by omega) ga gb).1]
          exact mem_insert_of_mem (hsa (by simp [S]))
        · intro hr
          rcases (mem_filter.mp hr).2 with h | h
          · omega
          · have := h 2 Nat.prime_two (by omega)
            omega
      · obtain ⟨hm,hr⟩ := mem_sdiff.mp h
        refine mem_sdiff.mpr ⟨?_,?_⟩
        · rw [(convention_balance (by omega) ga gb).1]
          exact mem_insert_of_mem hm
        · intro hnew'
          apply hr
          refine mem_filter.mpr ⟨ga.1.1 hm,?_⟩
          rcases (mem_filter.mp hnew').2 with h | h
          · exact Or.inl h
          · exact Or.inr fun p hp hd => lt_of_le_of_lt (by omega) (h p hp hd)
    have he : weight (n+1) (insert (n-1) P) = 1/2 + weight (n+1) P := by
      unfold weight
      rw [sum_insert hne, show n+1-(n-1) = 2 by omega]
      norm_num
    have hl : weight (n+1) (insert (n-1) P) ≤ properWeight (n+1) B := by
      unfold properWeight weight
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    change weight n P + _ + _ ≤ _
    linarith [hu n,hu (n+1),age_cost n _ hp (by omega)]
  · have hmono := age_mono ((fun _ hx => ga.1.1 (mem_sdiff.mp hx).1) : A \ S ⊆ Ico 1 n)
    linarith [hsum n,hsum (n+1)]

/-- Parity is recoverable from the sign of the proper increment alone. -/
theorem parity_iff {n : ℕ} {A B : Finset ℕ} (hn : 2 ≤ n)
    (ga : Greedy true n A) (gb : Greedy false (n+1) B) :
    2 ∣ n ↔ properWeight (n+1) B ≤ properWeight n A := by
  constructor
  · intro he
    unfold properWeight
    rw [even_proper_set (by omega) he ga gb]
    exact age_mono ((fun _ hx => ga.1.1 (mem_sdiff.mp hx).1))
  · intro h
    by_contra ho
    have hi := (odd_redistribution (by omega) ho ga gb).1
    linarith [show (0 : ℝ) ≤ 1/(n : ℝ) by positivity]

end Erdos460.RankDrop

#print axioms Erdos460.RankDrop.simultaneous_drop
#print axioms Erdos460.RankDrop.rough_drop
#print axioms Erdos460.RankDrop.recurring_drop_with_survivors
#print axioms Erdos460.RankDrop.post_drop
#print axioms Erdos460.RankDrop.interrupted_return
#print axioms Erdos460.RankDrop.convention_balance
#print axioms Erdos460.RankDrop.full_conventions_iff
#print axioms Erdos460.RankDrop.proper_loss_iff
#print axioms Erdos460.RankDrop.unbounded_redistribution
#print axioms Erdos460.RankDrop.even_proper_set
#print axioms Erdos460.RankDrop.odd_redistribution
#print axioms Erdos460.RankDrop.parity_iff
