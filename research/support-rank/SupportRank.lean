import AcquisitionFixedPoint

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.SupportRank
open Erdos460.Acquisition

/-- A later-only prime-support cover of the translate at d. The list
counts owner blocks, not prime occurrences. Zero is an actual owner. -/
def LateCover (n : Nat) (S : Nat → Prop) (d : Nat) (L : List Nat) : Prop :=
  (∀ b ∈ L, d < b ∧ S b) ∧
  ∀ p, Prime p → p ∣ n-d → ∃ b ∈ L, p ∣ n-b

def RankTests (n : Nat) (S : Nat → Prop) (k : Nat) : Prop :=
  ∀ d, d < n → 1 < n-d → ∀ L : List Nat, L.length ≤ k → ¬ LateCover n S d L

/-- Skip exactly offset 1. Every other offset follows the true rule,
including the anchor and strict endpoint. -/
def SkipGreedy (n : Nat) (S : Nat → Prop) : Prop :=
  ∀ d, S d ↔ d < n ∧ d ≠ 1 ∧
    ∀ b, b < d → S b → Nat.Coprime (n-d) (n-b)

def skipped (n d : Nat) : Prop :=
  d < n ∧ d ≠ 1 ∧ ∀ b, (hb : b < d) → skipped n b → Nat.Coprime (n-d) (n-b)
termination_by d

theorem skipped_spec (n : Nat) : SkipGreedy n (skipped n) := by
  intro d
  rw [skipped]

theorem skip_pairwise {n : Nat} {S : Nat → Prop} (h : SkipGreedy n S)
    {a b : Nat} (ha : S a) (hb : S b) (hne : a ≠ b) :
    Nat.Coprime (n-a) (n-b) := by
  by_cases hab : a < b
  · exact (((h b).mp hb).2.2 a hab ha).symm
  · exact ((h a).mp ha).2.2 b (by omega) hb

theorem skip_zero {n : Nat} {S : Nat → Prop} (h : SkipGreedy n S)
    (hn : 0 < n) : S 0 := by
  exact (h 0).mpr ⟨hn, by decide, fun b hb => by omega⟩

theorem skip_unit {n : Nat} {S : Nat → Prop} (h : SkipGreedy n S)
    (hn : 2 < n) : S (n-1) := by
  apply (h (n-1)).mpr
  refine ⟨by omega, by omega, ?_⟩
  intro b _ _
  rw [show n-(n-1)=1 by omega]
  apply (coprime_iff_no_common_prime (by decide : 0 < 1)).mpr
  intro p hp hpd
  have hle := Nat.le_of_dvd (by decide : 0 < 1) hpd
  have hp2 := hp.1
  omega

/-- Any scanned nonunit mark has a prime owned no later than that mark. -/
theorem skip_prime_used {n p : Nat} {S : Nat → Prop} (h : SkipGreedy n S)
    (hp : Prime p) (hpn : p ≤ n) (hne : n-p ≠ 1) :
    ∃ b, S b ∧ p ∣ n-b := by
  have hp2 := hp.1
  have hmark : n-(n-p)=p := by omega
  apply Classical.byContradiction
  intro hn
  have hs : S (n-p) := by
    apply (h (n-p)).mpr
    refine ⟨by omega, hne, ?_⟩
    intro b _ hb
    rw [hmark]
    apply (coprime_iff_no_common_prime (by omega : 0 < p)).mpr
    intro q hq hqd hqb
    rcases hp.2 q hqd with hq1 | hqp
    · have hq2 := hq.1
      omega
    · subst q
      exact hn ⟨b,hb,hqb⟩
  exact hn ⟨n-p,hs,by rw [hmark]; exact Nat.dvd_refl p⟩

theorem skip_complete {n : Nat} {S : Nat → Prop} (h : SkipGreedy n S)
    (hcomp : ¬ Prime (n-1)) :
    ∀ p, Prime p → p ≤ n → ∃ b, S b ∧ p ∣ n-b := by
  intro p hp hpn
  apply skip_prime_used h hp hpn
  intro he
  have hpeq : p = n-1 := by omega
  exact hcomp (hpeq ▸ hp)

/-- The full support obstruction follows just from admission plus
pairwise compatibility. This is the genuine greedy constraint. -/
theorem no_late_cover {n d : Nat} {S : Nat → Prop} {L : List Nat}
    (_hd : d < n) (hm : 1 < n-d)
    (pair : ∀ a b, S a → S b → a ≠ b → Nat.Coprime (n-a) (n-b))
    (admission : (∀ b, b < d → S b → Nat.Coprime (n-d) (n-b)) → S d) :
    ¬ LateCover n S d L := by
  intro hc
  have hs : S d := by
    apply admission
    intro b hbd hsb
    apply (coprime_iff_no_common_prime (by omega : 0 < n-d)).mpr
    intro p hp hpd hpb
    obtain ⟨c,hcL,hpc⟩ := hc.2 p hp hpd
    obtain ⟨hdc,hsc⟩ := hc.1 c hcL
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpb hpc
      (pair b c hsb hsc (by omega))
  obtain ⟨p,hp,hpd⟩ := prime_factor hm
  obtain ⟨c,hcL,hpc⟩ := hc.2 p hp hpd
  obtain ⟨hdc,hsc⟩ := hc.1 c hcL
  exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpc
    (pair d c hs hsc (by omega))

theorem genuine_rank_tests {n : Nat} {S : Nat → Prop}
    (h : Greedy n S) (k : Nat) : RankTests n S k := by
  intro d hd hm L _
  exact no_late_cover hd hm (fun _ _ ha hb hne => greedy_pairwise h ha hb hne)
    (fun had => (h d).mpr ⟨hd,had⟩)

theorem skip_no_late_cover {n d : Nat} {S : Nat → Prop} {L : List Nat}
    (h : SkipGreedy n S) (hd : d < n) (hm : 1 < n-d) (hne : d ≠ 1) :
    ¬ LateCover n S d L := by
  exact no_late_cover hd hm (fun _ _ ha hb hab => skip_pairwise h ha hb hab)
    (fun had => (h d).mpr ⟨hd,hne,had⟩)

/-- The primorial-minus-one translate is distributed into distinct
owners after the single omitted offset. No assumption on the rest
of the scan is used, and the anchor is included in all gap tests. -/
theorem skip_forces_owner {n D p : Nat} {S : Nat → Prop}
    (h : SkipGreedy n S) (hDn : D < n)
    (hmod : ∀ q, Prime q → q ≤ D → q ∣ n-1)
    (hp : Prime p) (hpD : p+1 ≤ D) :
    S (p+1) ∧ p ∣ n-(p+1) := by
  have hp2 := hp.1
  have hpd : p ∣ n-(p+1) := by
    have hh := Nat.dvd_sub (hmod p hp (by omega)) (Nat.dvd_refl p)
    rwa [show n-1-p=n-(p+1) by omega] at hh
  refine ⟨?_,hpd⟩
  apply (h (p+1)).mpr
  refine ⟨by omega,by omega,?_⟩
  intro b hb hsb
  apply (coprime_iff_no_common_prime (by omega : 0 < n-(p+1))).mpr
  intro q hq hqd hqb
  have hg := Nat.dvd_sub hqb hqd
  rw [show n-b-(n-(p+1))=p+1-b by omega] at hg
  have hqgap := Nat.le_of_dvd (by omega : 0 < p+1-b) hg
  have hqD : q ≤ D := by omega
  have hqp := Nat.dvd_sub (hmod q hq hqD) hqd
  rw [show n-1-(n-(p+1))=p by omega] at hqp
  rcases hp.2 q hqp with hq1 | hqe
  · have hq2 := hq.1
    omega
  · subst q
    have hbne := ((h b).mp hsb).2.1
    by_cases h0 : b = 0
    · subst b
      have hh := Nat.dvd_sub hqb (hmod p hp (by omega))
      rw [Nat.sub_zero,show n-(n-1)=1 by omega] at hh
      have hle := Nat.le_of_dvd (by decide : 0 < 1) hh
      omega
    · omega

/-- Pairwise coprimality forces the corresponding slot into EVERY
later-only support cover of the skipped translate. -/
theorem mandatory_slot {n D p : Nat} {S : Nat → Prop} {L : List Nat}
    (h : SkipGreedy n S) (hDn : D < n)
    (hmod : ∀ q, Prime q → q ≤ D → q ∣ n-1)
    (hp : Prime p) (hpD : p+1 ≤ D) (hc : LateCover n S 1 L) :
    p+1 ∈ L := by
  obtain ⟨hs,hpd⟩ := skip_forces_owner h hDn hmod hp hpD
  obtain ⟨b,hb,hpb⟩ := hc.2 p hp (hmod p hp (by omega))
  have hsb := (hc.1 b hb).2
  have he : b = p+1 := by
    by_cases he : b = p+1
    · exact he
    · exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpb hpd
        (skip_pairwise h hsb hs he))
  rwa [he] at hb

/-- A direct list pigeonhole, with duplicates in the cover allowed. -/
theorem mandatory_length {P L : List Nat} (hP : P.Nodup)
    (h : ∀ p ∈ P, p+1 ∈ L) : P.length ≤ L.length := by
  induction P generalizing L with
  | nil => simp
  | cons p P ih =>
    have hnd := List.nodup_cons.mp hP
    have hp : p+1 ∈ L := h p (by simp)
    have htail : ∀ q ∈ P, q+1 ∈ L.erase (p+1) := by
      intro q hq
      have hne : q+1 ≠ p+1 := by
        intro he
        have hqp : q=p := by omega
        subst q
        exact hnd.1 hq
      exact (List.mem_erase_of_ne hne).mpr (h q (by simp [hq]))
    have hle := ih hnd.2 htail
    have hlen := List.length_erase_of_mem hp
    have hpos := List.length_pos_of_mem hp
    simp only [List.length_cons]
    omega

theorem skip_rank_tests {n D k : Nat} {S : Nat → Prop} {P : List Nat}
    (h : SkipGreedy n S) (hDn : D < n)
    (hmod : ∀ q, Prime q → q ≤ D → q ∣ n-1)
    (hP : P.Nodup) (hPlen : k < P.length)
    (hPr : ∀ p ∈ P, Prime p ∧ p+1 ≤ D) :
    RankTests n S k := by
  intro d hd hm L hlen hc
  by_cases he : d = 1
  · subst d
    have hle := mandatory_length hP (fun p hp =>
      mandatory_slot h hDn hmod (hPr p hp).1 (hPr p hp).2 hc)
    omega
  · exact skip_no_late_cover h hd hm he hc

/-- Full coverage at the one skipped translate uses only later slots. -/
theorem skip_late_cover {n : Nat} {S : Nat → Prop}
    (h : SkipGreedy n S) (hcomp : ¬ Prime (n-1)) (hn : 2 < n) :
    ∃ L : List Nat, LateCover n S 1 L := by
  classical
  let L := (List.range n).filter (fun b => decide (1 < b ∧ S b))
  refine ⟨L, ?_, ?_⟩
  · intro b hb
    have hm : b < n ∧ (1 < b ∧ S b) := by simpa [L] using hb
    exact hm.2
  · intro p hp hpd
    have hp2 := hp.1
    have hpn : p ≤ n := (Nat.le_of_dvd (by omega : 0 < n-1) hpd).trans (by omega)
    obtain ⟨b,hs,hpb⟩ := skip_complete h hcomp p hp hpn
    have hb := (h b).mp hs
    have hbl : 1 < b := by
      by_cases h0 : b = 0
      · subst b
        have hh := Nat.dvd_sub hpb hpd
        rw [Nat.sub_zero,show n-(n-1)=1 by omega] at hh
        have hle := Nat.le_of_dvd (by decide : 0 < 1) hh
        omega
      · have hbne := hb.2.1
        omega
    exact ⟨b,by simp [L,hb.1,hbl,hs],hpb⟩

/-- Finite core: complete, anchored, pairwise coprime, unit included,
all rank-k tests passed, yet not a genuine greedy history. -/
theorem fake_rank_obstruction {n D k : Nat} {P : List Nat}
    (hn : 2 < n) (hDn : D < n) (hcomp : ¬ Prime (n-1))
    (hmod : ∀ q, Prime q → q ≤ D → q ∣ n-1)
    (hP : P.Nodup) (hPlen : k < P.length)
    (hPr : ∀ p ∈ P, Prime p ∧ p+1 ≤ D) :
    ∃ S : Nat → Prop,
      (∀ b, S b → b < n) ∧ S 0 ∧ S (n-1) ∧
      (∀ a b, S a → S b → a ≠ b → Nat.Coprime (n-a) (n-b)) ∧
      (∀ p, Prime p → p ≤ n → ∃ b, S b ∧ p ∣ n-b) ∧
      RankTests n S k ∧ ¬ Greedy n S := by
  let S := skipped n
  have h : SkipGreedy n S := skipped_spec n
  have ht := skip_rank_tests h hDn hmod hP hPlen hPr
  refine ⟨S,fun b hb => ((h b).mp hb).1,skip_zero h (by omega),
    skip_unit h hn,fun _ _ ha hb hne => skip_pairwise h ha hb hne,
    skip_complete h hcomp,ht,?_⟩
  intro hg
  obtain ⟨L,hc⟩ := skip_late_cover h hcomp hn
  exact genuine_rank_tests hg L.length 1 (by omega) (by omega) L (by omega) hc

-- Concrete positive/falsifier and boundary controls; all are theorem proofs.
private theorem prime_two : Prime 2 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hd0 : d ≠ 0 := by intro he; subst d; simp at hd
  omega

private theorem prime_three : Prime 3 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
  have hd0 : d ≠ 0 := by intro he; subst d; simp at hd
  have hd2 : d ≠ 2 := by intro he; subst d; exact (by decide : ¬ 2 ∣ 3) hd
  omega

private theorem prime_five : Prime 5 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by decide : 0 < 5) hd
  have hd0 : d ≠ 0 := by intro he; subst d; simp at hd
  have hd2 : d ≠ 2 := by intro he; subst d; exact (by decide : ¬ 2 ∣ 5) hd
  have hd3 : d ≠ 3 := by intro he; subst d; exact (by decide : ¬ 3 ∣ 5) hd
  have hd4 : d ≠ 4 := by intro he; subst d; exact (by decide : ¬ 4 ∣ 5) hd
  omega

private theorem small_divisibility (p : Nat) (hp : Prime p) (hle : p ≤ 6) :
    p ∣ 31-1 := by
  have hp2 := hp.1
  have hp4 : p ≠ 4 := by
    intro he
    subst p
    have hh := hp.2 2 (by decide : 2 ∣ 4)
    omega
  have hp6 : p ≠ 6 := by
    intro he
    subst p
    have hh := hp.2 2 (by decide : 2 ∣ 6)
    omega
  have he : p=2 ∨ p=3 ∨ p=5 := by omega
  rcases he with rfl | rfl | rfl <;> decide

private theorem small_list_primes :
    ∀ p ∈ ([2,3,5] : List Nat), Prime p ∧ p+1 ≤ 6 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨prime_two,by decide⟩
  · exact ⟨prime_three,by decide⟩
  · exact ⟨prime_five,by decide⟩

theorem rank_two_31 : RankTests 31 (skipped 31) 2 :=
  skip_rank_tests (skipped_spec 31) (D:=6) (P:=[2,3,5])
    (by decide) small_divisibility (by decide) (by decide) small_list_primes

theorem rank_three_fails_31 : ¬ RankTests 31 (skipped 31) 3 := by
  intro h
  have hcov : LateCover 31 (skipped 31) 1 [3,4,6] := by
    constructor
    · intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨by decide,(skip_forces_owner (skipped_spec 31) (D:=6)
          (by decide) small_divisibility prime_two (by decide)).1⟩
      · exact ⟨by decide,(skip_forces_owner (skipped_spec 31) (D:=6)
          (by decide) small_divisibility prime_three (by decide)).1⟩
      · exact ⟨by decide,(skip_forces_owner (skipped_spec 31) (D:=6)
          (by decide) small_divisibility prime_five (by decide)).1⟩
    · intro p hp hd
      have hp2 := hp.1
      have hle := Nat.le_of_dvd (by decide : 0 < 31-1) hd
      have hh : ∀ i : Fin 31, i.val ∣ 30 →
          i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=6 ∨
          i.val=10 ∨ i.val=15 ∨ i.val=30 := by decide
      have he : p=1 ∨ p=2 ∨ p=3 ∨ p=5 ∨ p=6 ∨ p=10 ∨ p=15 ∨ p=30 :=
        hh ⟨p,by omega⟩ hd
      rcases he with h1 | h2 | h3 | h5 | h6 | h10 | h15 | h30
      · omega
      · subst p; exact ⟨3,by decide,by decide⟩
      · subst p; exact ⟨4,by decide,by decide⟩
      · subst p; exact ⟨6,by decide,by decide⟩
      · subst p; have ht := hp.2 2 (by decide : 2 ∣ 6); omega
      · subst p; have ht := hp.2 2 (by decide : 2 ∣ 10); omega
      · subst p; have ht := hp.2 3 (by decide : 3 ∣ 15); omega
      · subst p; have ht := hp.2 2 (by decide : 2 ∣ 30); omega
  exact h 1 (by decide) (by decide) [3,4,6] (by decide) hcov

theorem genuine_31_passes : RankTests 31 (selected 31) 3 :=
  genuine_rank_tests (selected_greedy 31) 3

theorem strict_boundary_31 : ¬ skipped 31 31 :=
  fun hs => by have hh := ((skipped_spec 31) 31).mp hs; omega

#print axioms skipped_spec
#print axioms skip_pairwise
#print axioms skip_zero
#print axioms skip_unit
#print axioms skip_prime_used
#print axioms skip_complete
#print axioms no_late_cover
#print axioms genuine_rank_tests
#print axioms skip_no_late_cover
#print axioms skip_forces_owner
#print axioms mandatory_slot
#print axioms mandatory_length
#print axioms skip_rank_tests
#print axioms skip_late_cover
#print axioms fake_rank_obstruction
#print axioms rank_two_31
#print axioms rank_three_fails_31
#print axioms genuine_31_passes
#print axioms strict_boundary_31

end Erdos460.SupportRank
