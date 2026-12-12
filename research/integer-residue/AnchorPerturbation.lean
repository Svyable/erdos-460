import IntegerResidue
import Lean.Elab.Tactic.Omega

namespace Erdos460.IntegerResidue
open Acquisition

/-- An extra fixed coprimality constraint, applied before greedy selection. -/
def Restricted (n : Nat) (F T : Nat → Prop) : Prop :=
  ∀ d, T d ↔ d < n ∧ F d ∧
    ∀ a, a < d → T a → Nat.Coprime (n-d) (n-a)

/-- The shift from n to n+1 is exactly a single extra anchor after
the first accepted offset. This does not assume monotonicity of greedy. -/
theorem successor_restriction {n : Nat} {T : Nat → Prop}
    (h : Greedy (n+1) T) (hn : 0<n) :
    Restricted n (fun d => Nat.Coprime (n-d) (n+1)) (fun d => T (d+1)) := by
  have h0 := greedy_zero h (by omega)
  intro d
  constructor
  · intro hd
    obtain ⟨hdn,hc⟩ := (h (d+1)).mp hd
    have hf := hc 0 (by omega) h0
    rw [show n+1-(d+1)=n-d by omega, Nat.sub_zero] at hf
    refine ⟨by omega,hf,?_⟩
    intro a ha hTa
    have he := hc (a+1) (by omega) hTa
    rwa [show n+1-(d+1)=n-d by omega,show n+1-(a+1)=n-a by omega] at he
  · rintro ⟨hdn,hf,hc⟩
    apply (h (d+1)).mpr
    refine ⟨by omega,?_⟩
    intro a ha hTa
    rw [show n+1-(d+1)=n-d by omega]
    by_cases ha0 : a=0
    · subst a
      simpa using hf
    · have ha' : a-1<d := by omega
      have hTa' : T (a-1+1) := by rwa [show a-1+1=a by omega]
      have hh := hc (a-1) ha' hTa'
      rwa [show n-(a-1)=n+1-a by omega] at hh

def Root (F S : Nat → Prop) (d : Nat) : Prop := S d ∧ ¬ F d

def Changed (S T : Nat → Prop) (d : Nat) : Prop :=
  (S d ∧ ¬ T d) ∨ (T d ∧ ¬ S d)

theorem removed_or_earlier_added {n d : Nat} {F S T : Nat → Prop}
    (hg : Greedy n S) (ht : Restricted n F T)
    (hs : S d) (hn : ¬ T d) :
    Root F S d ∨ ∃ b, b<d ∧ T b ∧ ¬ S b ∧ ¬ Nat.Coprime (n-d) (n-b) := by
  classical
  by_cases hf : F d
  · by_cases he : ∃ b, b<d ∧ T b ∧ ¬ Nat.Coprime (n-d) (n-b)
    · obtain ⟨b,hb,hTb,hc⟩ := he
      exact Or.inr ⟨b,hb,hTb,fun hSb => hc (((hg d).mp hs).2 b hb hSb),hc⟩
    · exfalso
      apply hn
      apply (ht d).mpr
      refine ⟨((hg d).mp hs).1,hf,?_⟩
      intro b hb hTb
      by_cases hc : Nat.Coprime (n-d) (n-b)
      · exact hc
      · exact False.elim (he ⟨b,hb,hTb,hc⟩)
  · exact Or.inl ⟨hs,hf⟩

theorem added_has_earlier_removed {n d : Nat} {F S T : Nat → Prop}
    (hg : Greedy n S) (ht : Restricted n F T)
    (hT : T d) (hS : ¬ S d) :
    ∃ b, b<d ∧ S b ∧ ¬ T b ∧ ¬ Nat.Coprime (n-d) (n-b) := by
  classical
  by_cases he : ∃ b, b<d ∧ S b ∧ ¬ Nat.Coprime (n-d) (n-b)
  · obtain ⟨b,hb,hSb,hc⟩ := he
    exact ⟨b,hb,hSb,fun hTb => hc (((ht d).mp hT).2.2 b hb hTb),hc⟩
  · exfalso
    apply hS
    apply (hg d).mpr
    refine ⟨((ht d).mp hT).1,?_⟩
    intro b hb hSb
    by_cases hc : Nat.Coprime (n-d) (n-b)
    · exact hc
    · exact False.elim (he ⟨b,hb,hSb,hc⟩)

/-- Every changed decision has a chronological path to an actual
old selected mark forbidden directly by the new anchor. -/
inductive RootPath (n : Nat) (F S T : Nat → Prop) : Nat → Nat → Prop
  | root {d} : Root F S d → RootPath n F S T d d
  | step {r b d} : RootPath n F S T r b → b<d →
      ¬ Nat.Coprime (n-d) (n-b) → Changed S T d → RootPath n F S T r d

theorem changed_has_root {n : Nat} {F S T : Nat → Prop}
    (hg : Greedy n S) (ht : Restricted n F T) (d : Nat)
    (hd : Changed S T d) :
    ∃ r, r≤d ∧ Root F S r ∧ RootPath n F S T r d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rcases hd with ⟨hs,hn⟩|⟨hT,hS⟩
    · rcases removed_or_earlier_added hg ht hs hn with hr|⟨b,hb,hTb,hSb,hc⟩
      · exact ⟨d,Nat.le_refl _,hr,RootPath.root hr⟩
      · obtain ⟨r,hr,hroot,hpath⟩ := ih b hb (Or.inr ⟨hTb,hSb⟩)
        exact ⟨r,by omega,hroot,RootPath.step hpath hb hc (Or.inl ⟨hs,hn⟩)⟩
    · obtain ⟨b,hb,hSb,hTb,hc⟩ := added_has_earlier_removed hg ht hT hS
      obtain ⟨r,hr,hroot,hpath⟩ := ih b hb (Or.inl ⟨hSb,hTb⟩)
      exact ⟨r,by omega,hroot,RootPath.step hpath hb hc (Or.inr ⟨hT,hS⟩)⟩

/-- Each direct root has a prime divisor of n+1 that costs at least
its own distance q-1; distinct roots cannot share such a prime. -/
theorem direct_root_prime {n d : Nat} {S : Nat → Prop}
    (hg : Greedy n S)
    (hr : Root (fun d => Nat.Coprime (n-d) (n+1)) S d) :
    ∃ q, Prime q ∧ q ∣ n+1 ∧ q ∣ n-d ∧ q ≤ d+1 := by
  have hd := ((hg d).mp hr.1).1
  by_cases he : ∃ q, Prime q ∧ q ∣ n-d ∧ q ∣ n+1
  · obtain ⟨q,hq,hqd,hqn⟩ := he
    have hdiv := Nat.dvd_sub hqn hqd
    rw [show n+1-(n-d)=d+1 by omega] at hdiv
    exact ⟨q,hq,hqn,hqd,Nat.le_of_dvd (by omega) hdiv⟩
  · exfalso
    apply hr.2
    apply (coprime_iff_no_common_prime (by omega : 0<n-d)).mpr
    intro q hq hqd hqn
    exact he ⟨q,hq,hqd,hqn⟩

theorem root_prime_injective {n d e q : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hd : S d) (he : S e)
    (hq : Prime q) (hqd : q ∣ n-d) (hqe : q ∣ n-e) : d=e :=
  unique_owner hg hq hd he hqd hqe

/-- A primorial-type anchor eliminates all root locations below Y.
The first divergence of the two shifted scans cannot be earlier. -/
theorem shifted_prefix_agrees {n Y d : Nat} {S T : Nat → Prop}
    (hg : Greedy n S) (ht : Greedy (n+1) T) (hn : 0<n)
    (hw : ∀ q, Prime q → q≤Y → q ∣ n) (hd : d+1≤Y) :
    S d ↔ T (d+1) := by
  classical
  have hR := successor_restriction ht hn
  have hno : ¬ Changed S (fun a => T (a+1)) d := by
    intro hc
    obtain ⟨r,hr,hroot,_⟩ := changed_has_root hg hR d hc
    obtain ⟨q,hq,hqn,_,hqle⟩ := direct_root_prime hg hroot
    have hqN := hw q hq (by omega)
    have hh := Nat.dvd_sub hqn hqN
    rw [show n+1-n=1 by omega] at hh
    have hle := Nat.le_of_dvd (by decide : 0<1) hh
    have := hq.1
    omega
  constructor
  · intro hs
    by_cases hT : T (d+1)
    · exact hT
    · exact False.elim (hno (Or.inl ⟨hs,hT⟩))
  · intro hT
    by_cases hs : S d
    · exact hs
    · exact False.elim (hno (Or.inr ⟨hT,hs⟩))

end Erdos460.IntegerResidue

#print axioms Erdos460.IntegerResidue.successor_restriction
#print axioms Erdos460.IntegerResidue.changed_has_root
#print axioms Erdos460.IntegerResidue.direct_root_prime
#print axioms Erdos460.IntegerResidue.root_prime_injective
#print axioms Erdos460.IntegerResidue.shifted_prefix_agrees
