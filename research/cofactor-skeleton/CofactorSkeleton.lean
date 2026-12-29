import Finite

set_option warningAsError true

namespace Erdos460

/-!
The *anchored cofactor injection*. This proof makes no assumptions about
how prime witnesses are assigned beyond the actual greedy rule.
Every prime p<n is owned either by the anchor n or by a selected
translate. A missing prime p>=T is therefore absorbed by k*p with
2<=k<=T when n<=T*T. If two different p reused k, their owners
would share k>1, violating coprimality.
-/

/-- Including the initial translate n preserves pairwise coprimality. -/
theorem anchored_pairwise {n : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) :
    ((insert n A : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  change x ∈ insert n A at hx
  change y ∈ insert n A at hy
  rcases Finset.mem_insert.mp hx with hxe | hxA
  · rcases Finset.mem_insert.mp hy with hye | hyA
    · exact (hxy (hxe.trans hye.symm)).elim
    · rw [hxe]
      exact (hG.2.1 y hyA rfl).symm
  · rcases Finset.mem_insert.mp hy with hye | hyA
    · rw [hye]
      exact hG.2.1 x hxA rfl
    · exact hG.1.2 hxA hyA hxy

/-- A finite family of pairwise coprime composite owners can use each
integer cofactor k>=2 at most once. No factorization or primality
of the markers is required. -/
theorem anchored_cofactor_injection {T : ℕ}
    (B E : Finset ℕ) (k : ℕ → ℕ)
    (hB : (B : Set ℕ).Pairwise Nat.Coprime)
    (hk : ∀ p ∈ E, 2 ≤ k p ∧ k p ≤ T ∧ k p * p ∈ B) :
    E.card ≤ T-1 := by
  classical
  have hh : E.card ≤ (Finset.Ico 2 (T+1)).card := by
    apply Finset.card_le_card_of_injOn k
    · intro p hp
      exact Finset.mem_Ico.mpr (by have h := hk p hp; omega)
    · intro p hp r hr hsame
      by_contra hne
      have hkpos : 0 < k p := by have h := (hk p hp).1; omega
      have hneprod : k p * p ≠ k r * r := by
        intro he
        have he' : k p * p = k p * r := by
          rwa [← hsame] at he
        have hepr : p = r := Nat.mul_left_cancel hkpos he'
        exact hne hepr
      have hc : Nat.Coprime (k p * p) (k r * r) :=
        hB (hk p hp).2.2 (hk r hr).2.2 hneprod
      have hd1 : k p ∣ k p * p := dvd_mul_right _ _
      have hd2 : k p ∣ k r * r := by
        rw [← hsame]
        exact dvd_mul_right _ _
      have hd : k p ∣ Nat.gcd (k p * p) (k r * r) :=
        Nat.dvd_gcd hd1 hd2
      have hdivone : k p ∣ 1 := by
        have hgcd : Nat.gcd (k p * p) (k r * r) = 1 := hc
        simpa only [hgcd] using hd
      have hle : k p ≤ 1 := Nat.le_of_dvd (by decide) hdivone
      omega
  simp only [Finset.card_Ico] at hh
  omega

/-- Every prime p<n has an owner in the actual anchored greedy history,
either a selected translate or the initial translate n. -/
theorem anchored_prime_owner {n p : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hp : p.Prime) (hpn : p < n) :
    ∃ m ∈ insert n A, p ∣ m := by
  by_cases hd : p ∣ n
  · exact ⟨n, Finset.mem_insert_self _ _, hd⟩
  · obtain ⟨m,hm,hpm⟩ := prime_used hG hp hpn (fun _ => hd)
    exact ⟨m, Finset.mem_insert_of_mem hm, hpm⟩

/-- Core finite prime-skeleton theorem. At most T-1 primes p in [T,n)
are missing as standalone translates, provided n<=T². This counts
prime divisors of n as well as primes absorbed by selected composites. -/
theorem anchored_missing_large_primes {n T : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hn : n ≤ T*T) :
    ((Finset.Ico T n).filter
      (fun p => p.Prime ∧ p ∉ A)).card ≤ T-1 := by
  classical
  let E := (Finset.Ico T n).filter (fun p => p.Prime ∧ p ∉ A)
  let B := insert n A
  have hB : (B : Set ℕ).Pairwise Nat.Coprime := anchored_pairwise hG
  have hw : ∀ p ∈ E, ∃ k, 2 ≤ k ∧ k ≤ T ∧ k*p ∈ B := by
    intro p hpE
    obtain ⟨hband, hp, hmiss⟩ := by
      have h := Finset.mem_filter.mp hpE
      exact ⟨Finset.mem_Ico.mp h.1, h.2.1, h.2.2⟩
    have hpos : 0 < p := hp.pos
    obtain ⟨m, hm, hdiv⟩ := anchored_prime_owner hG hp hband.2
    have hmpos : 0 < m := by
      rcases Finset.mem_insert.mp hm with h | h
      · rw [h]
        omega
      · exact (Finset.mem_Ico.mp (hG.1.1 h)).1
    have hmle : m ≤ n := by
      rcases Finset.mem_insert.mp hm with h | h
      · omega
      · exact (Finset.mem_Ico.mp (hG.1.1 h)).2.le
    have hmne : m ≠ p := by
      intro heq
      rcases Finset.mem_insert.mp hm with h | h
      · omega
      · exact hmiss (heq ▸ h)
    obtain ⟨k,hk⟩ := hdiv
    have hk0 : k ≠ 0 := by
      intro heq
      simp [heq] at hk
      omega
    have hk1 : k ≠ 1 := by
      intro heq
      have heqm : m = p := by simpa [heq] using hk
      exact hmne heqm
    have hk2 : 2 ≤ k := by omega
    have hbound : m ≤ p*T := by
      calc
        m ≤ n := hmle
        _ ≤ T*T := hn
        _ ≤ p*T := Nat.mul_le_mul_right T hband.1
    have hkt : k ≤ T := by
      by_contra hnot
      have hbig : T+1 ≤ k := by omega
      have hprod := Nat.mul_le_mul_left p hbig
      have hstep : p*T < p*(T+1) := by
        rw [Nat.mul_succ]
        omega
      rw [hk] at hbound
      omega
    exact ⟨k,hk2,hkt,by simpa [B,hk,mul_comm] using hm⟩
  let pick : ℕ → ℕ := fun p =>
    if h : p ∈ E then Classical.choose (hw p h) else 0
  have hspec : ∀ p ∈ E, 2 ≤ pick p ∧ pick p ≤ T ∧ pick p*p ∈ B := by
    intro p hp
    have heq : pick p = Classical.choose (hw p hp) := by
      simp only [pick, dif_pos hp]
    rw [heq]
    exact Classical.choose_spec (hw p hp)
  exact anchored_cofactor_injection B E pick hB hspec

#print axioms anchored_pairwise
#print axioms anchored_cofactor_injection
#print axioms anchored_prime_owner
#print axioms anchored_missing_large_primes
end Erdos460
