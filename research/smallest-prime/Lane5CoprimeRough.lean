namespace Erdos460.Lane5

/-!
# Lane 5: Coprime–Rough Decomposition and Power-Tower Block Iteration

Pure core Lean 4 (no Mathlib) structural theorems motivated by the Lane 5
rough-vs-coprime sweep (primorials `11#`..`19#`) and `SingleBlockSurvival M c`:

1. `coprime_of_rough`: For *every* `1 ≤ a < n`, `Rough n a → Nat.Coprime n a`
   (no `a ≤ √n` restriction needed, since any common prime factor satisfies `p ≤ a`).
2. `rough_iff_coprime_and_nonDvd_free`: Exact decomposition of `Rough n a` into
   `Nat.Coprime n a` plus avoidance of primes `p ≤ a` with `¬ (p ∣ n)`.
   Every prime divisor of `n` is automatically *innocent* on the coprime set.
3. `rough_iff_coprime_of_all_primes_dvd`: Whenever every prime `p ≤ a` divides `n`
   (in particular for primorials `P_k` and `a < p_{k+1}`), `Rough n a ↔ Nat.Coprime n a`.
4. `tower_blocks_sum_ge`: Power-tower iteration skeleton for `SingleBlockSurvival M c`:
   if `2 ≤ y₀`, `2 ≤ M`, and every block `(y₀^(M^k), y₀^(M^(k+1))]` for `k < K`
   has weight sum at least `c`, then the interval `(y₀, y₀^(M^K)]` has weight sum
   at least `K * c`.

Proof status: exact structural lemmas only. Does **not** prove
`SingleBlockSurvival M c` or `erdos_460.parts.iii`.
-/

/-- Elementary primality predicate in core Lean. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ m : Nat, m ∣ p → m = 1 ∨ m = p

/-- Every natural number `≥ 2` has a prime divisor. -/
theorem exists_prime_dvd_aux : ∀ (n : Nat), 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro k ih hk
  by_cases hprime : IsPrime k
  · exact ⟨k, hprime, Nat.dvd_refl k⟩
  · have hex : ∃ m : Nat, m ∣ k ∧ m ≠ 1 ∧ m ≠ k := by
      apply Classical.byContradiction
      intro hno
      apply hprime
      refine ⟨hk, ?_⟩
      intro m hm
      apply Classical.byContradiction
      intro hne
      apply hno
      exact ⟨m, hm, fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
    obtain ⟨m, hmk, hm1, hmkne⟩ := hex
    have hkpos : 0 < k := by omega
    have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmk hkpos
    have hmle : m ≤ k := Nat.le_of_dvd hkpos hmk
    have hmlt : m < k := Nat.lt_of_le_of_ne hmle hmkne
    obtain ⟨p, hp, hpm⟩ := ih m hmlt (by omega)
    exact ⟨p, hp, Nat.dvd_trans hpm hmk⟩

/-- `a`-roughness of `n - a`: no prime `p ≤ a` divides `n - a`. -/
def Rough (n a : Nat) : Prop :=
  ∀ p : Nat, IsPrime p → p ≤ a → ¬ (p ∣ (n - a))

/-- If `a ≤ n` and `p ∣ n`, then `p ∣ n - a ↔ p ∣ a`. -/
theorem dvd_sub_iff_of_dvd_left {p n a : Nat} (han : a ≤ n) (hpn : p ∣ n) :
    p ∣ (n - a) ↔ p ∣ a := by
  constructor
  · intro hps
    have hadd : (n - a) + a = n := Nat.sub_add_cancel han
    have h := (Nat.dvd_add_right hps).mp (hadd ▸ hpn)
    exact h
  · intro hpa
    exact Nat.dvd_sub hpn hpa

/-- **Unconditional coprimality of rough offsets.**
For every `1 ≤ a < n`, `Rough n a → Nat.Coprime n a`. -/
theorem coprime_of_rough {n a : Nat} (ha1 : 1 ≤ a) (han : a ≤ n) (h : Rough n a) :
    Nat.Coprime n a := by
  unfold Nat.Coprime
  by_cases hg : Nat.gcd n a = 1
  · exact hg
  · exfalso
    have hgpos : 0 < Nat.gcd n a := Nat.gcd_pos_of_pos_right n (by omega)
    have hg2 : 2 ≤ Nat.gcd n a := by omega
    obtain ⟨p, hp, hpg⟩ := exists_prime_dvd_aux (Nat.gcd n a) hg2
    have hpn : p ∣ n := Nat.dvd_trans hpg (Nat.gcd_dvd_left n a)
    have hpa : p ∣ a := Nat.dvd_trans hpg (Nat.gcd_dvd_right n a)
    have hple : p ≤ a := Nat.le_of_dvd (by omega) hpa
    have hpsub : p ∣ (n - a) := (dvd_sub_iff_of_dvd_left han hpn).mpr hpa
    exact h p hp hple hpsub

/-- **Exact Lane 5 decomposition.**
`Rough n a` holds if and only if `n` and `a` are coprime *and* no prime `p ≤ a`
not dividing `n` divides `n - a`. Every prime divisor of `n` is automatically
eliminated as a killer on the coprime set. -/
theorem rough_iff_coprime_and_nonDvd_free {n a : Nat} (ha1 : 1 ≤ a) (han : a ≤ n) :
    Rough n a ↔
      Nat.Coprime n a ∧ ∀ p : Nat, IsPrime p → p ≤ a → ¬ (p ∣ n) → ¬ (p ∣ (n - a)) := by
  constructor
  · intro hr
    exact ⟨coprime_of_rough ha1 han hr, fun p hp hpa _ => hr p hp hpa⟩
  · rintro ⟨hcop, hfree⟩ p hp hpa hpsub
    by_cases hpn : p ∣ n
    · have hp_dvd_a : p ∣ a := (dvd_sub_iff_of_dvd_left han hpn).mp hpsub
      have hp_dvd_g : p ∣ Nat.gcd n a := Nat.dvd_gcd hpn hp_dvd_a
      rw [hcop] at hp_dvd_g
      have := Nat.le_of_dvd (by omega) hp_dvd_g
      have := hp.1
      omega
    · exact hfree p hp hpa hpn hpsub

/-- **Primorial corollary.**
Whenever every prime `p ≤ a` divides `n` (in particular for `n = P_k` and
`a < p_{k+1}`), roughness and coprimality coincide identically. -/
theorem rough_iff_coprime_of_all_primes_dvd {n a : Nat} (ha1 : 1 ≤ a) (han : a ≤ n)
    (hall : ∀ p : Nat, IsPrime p → p ≤ a → p ∣ n) :
    Rough n a ↔ Nat.Coprime n a := by
  rw [rough_iff_coprime_and_nonDvd_free ha1 han]
  constructor
  · exact And.left
  · intro hcop
    exact ⟨hcop, fun p hp hpa hnot => absurd (hall p hp hpa) hnot⟩

/-! ## Power-tower block iteration skeleton for `SingleBlockSurvival M c` -/

/-- Sum of a `Nat`-valued weight function over the half-open interval `(lo, hi]`. -/
def sumIoc (w : Nat → Nat) (lo hi : Nat) : Nat :=
  ((List.range (hi - lo)).map (fun i => w (lo + 1 + i))).sum

theorem sumIoc_append (w : Nat → Nat) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    sumIoc w a b + sumIoc w b c = sumIoc w a c := by
  unfold sumIoc
  have hlen : c - a = (b - a) + (c - b) := by omega
  rw [hlen, List.range_add, List.map_append, List.sum_append]
  congr 1
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  change w (b + 1 + i) = w (a + 1 + (b - a + i))
  congr 1
  omega

/-- Power-tower boundary sequence: `tower y₀ M k = y₀ ^ (M ^ k)`. -/
def tower (y₀ M k : Nat) : Nat :=
  y₀ ^ (M ^ k)

theorem tower_mono_succ {y₀ M k : Nat} (hy : 1 ≤ y₀) (hM : 1 ≤ M) :
    tower y₀ M k ≤ tower y₀ M (k + 1) := by
  unfold tower
  have hpow : M ^ k ≤ M ^ (k + 1) := by
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul_left (M ^ k) hM
    simpa using this
  exact Nat.pow_le_pow_right hy hpow

theorem tower_le_tower {y₀ M a b : Nat} (hy : 1 ≤ y₀) (hM : 1 ≤ M) (hab : a ≤ b) :
    tower y₀ M a ≤ tower y₀ M b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · exact Nat.le_trans (ih h) (tower_mono_succ hy hM)
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

/-- **Power-tower iteration lemma (abstract skeleton for `SingleBlockSurvival`).**
If every single block `(tower y₀ M k, tower y₀ M (k + 1)]` for `k < K` has
weight sum at least `c`, then `(y₀, tower y₀ M K]` has weight sum at least `K * c`. -/
theorem tower_blocks_sum_ge (w : Nat → Nat) {y₀ M K c : Nat}
    (hy : 1 ≤ y₀) (hM : 1 ≤ M)
    (hblock : ∀ k : Nat, k < K → c ≤ sumIoc w (tower y₀ M k) (tower y₀ M (k + 1))) :
    K * c ≤ sumIoc w y₀ (tower y₀ M K) := by
  have haux : ∀ k : Nat,
      (∀ j : Nat, j < k → c ≤ sumIoc w (tower y₀ M j) (tower y₀ M (j + 1))) →
      k * c ≤ sumIoc w (tower y₀ M 0) (tower y₀ M k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hb
      have hprev := ih (fun j hj => hb j (by omega))
      have hlast := hb k (by omega)
      have hsplit := sumIoc_append w
        (tower_le_tower hy hM (Nat.zero_le k))
        (tower_mono_succ (k := k) hy hM)
      rw [Nat.succ_mul]
      omega
  have hy0 : tower y₀ M 0 = y₀ := by simp [tower]
  have := haux K hblock
  rwa [hy0] at this

#print axioms coprime_of_rough
#print axioms rough_iff_coprime_and_nonDvd_free
#print axioms rough_iff_coprime_of_all_primes_dvd
#print axioms tower_blocks_sum_ge

end Erdos460.Lane5
