import research.PowerWindow
import research.HeightCharge

open Finset
namespace Erdos460.PowerWindow
open SixReturns HeightCharge

/-- The prime reaches a genuinely later selected proper mark. -/
def Later (n s p q : ℕ) (A : Finset ℕ) : Prop :=
  ∃ m ∈ A \ roughSet n, m < n-(s+p) ∧ q ∣ m

/-- At six returns we also allow an earlier blocker whose prime power
crosses the larger horizon T and whose prime is within a factor 100. -/
def Arrival (short : Bool) (n s T p : ℕ) (A : Finset ℕ) : Prop :=
  ∃ q, Key n s T p q ∧ (Later n s p q A ∨
    (short = false ∧ s+p < 100*q ∧ 14*q ≤ s+p ∧
      (∃ m ∈ insert n A, n-(s+p) < m ∧ q ∣ m) ∧
      ∃ k : ℕ, T < q^k ∧ q^k ∣ n-(s+p)))

noncomputable def live (short : Bool) (n s D T : ℕ) (A : Finset ℕ) :=
  open Classical in (residual short n s D A).filter fun p => Arrival short n s T p A

def costDiv (short : Bool) : ℕ := if short then 10 else 100

private theorem backward {short : Bool} {n s D T p q : ℕ} {A : Finset ℕ}
    (G : Greedy true n A) (hs : s ≤ 1) (even : 2 ∣ n-s) (hi : s+D < n)
    (hp : p ∈ residual short n s D A) (key : Key n s T p q)
    (no : ¬ Arrival short n s T p A) :
    q ∈ insert 3 (sources n s D) ∧ costDiv short*q ≤ s+p ∧
      ∃ k : ℕ, T < q^k ∧ q^k ∣ n-(s+p) := by
  classical
  have h := (mem_filter.mp hp).1
  obtain ⟨r,rej,_⟩ := mem_filter.mp h
  have ran := mem_Icc.mp (mem_filter.mp r).1
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp key.1
  have past : ∃ m ∈ insert n A, n-(s+p) < m ∧ q ∣ m := by
    by_cases a : q ∣ n
    · exact ⟨n,mem_insert_self _ _,by omega,a⟩
    have u := Nat.le_of_dvd (by omega : 0 < n-(s+p)) d
    obtain ⟨m,hm,dm⟩ := prime_used G pr (by omega) (fun _ => a)
    rcases lt_trichotomy m (n-(s+p)) with l | e | g
    · exfalso
      apply no
      refine ⟨q,key,.inl ⟨m,mem_sdiff.mpr ⟨hm,?_⟩,l,dm⟩⟩
      intro t
      have v := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub d dm)
      rcases (mem_filter.mp t).2 with z | f
      · rw [z] at dm
        exact pr.not_dvd_one dm
      · have := f q pr dm
        omega
    · exact False.elim (rej (e ▸ hm))
    · exact ⟨m,mem_insert_of_mem hm,g,dm⟩
  obtain ⟨m,hm,l,dm⟩ := past
  have mn : m ≤ n := by
    rcases mem_insert.mp hm with e | u
    · omega
    · exact (mem_Ico.mp (G.1.1 u)).2.le
  obtain ⟨src,gap⟩ := (outside_gap short G hs even hi h).2 m hm l q pr dm d
  have u := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub dm d)
  have high := key.2.resolve_left (by omega)
  refine ⟨mem_insert.mpr src.symm,?_,high⟩
  cases short
  · change 14*q ≤ m-(n-(s+p)) at gap
    change 100*q ≤ s+p
    exact le_of_not_gt fun z => no ⟨q,key,.inr ⟨rfl,z,by omega,⟨m,hm,l,dm⟩,high⟩⟩
  · change 10*q ≤ m-(n-(s+p)) at gap
    change 10*q ≤ s+p
    omega

private theorem missing {short : Bool} {n s D T : ℕ} {A : Finset ℕ}
    (G : Greedy true n A) (hs : s ≤ 1) (even : 2 ∣ n-s) (lo : 3 ≤ D)
    (dt : D ≤ T) (np : 1 < n-(s+T))
    (big : Real.log T * (harmonic (s+T) : ℝ)^2 ≤ Real.log (n-(s+T):ℕ)) :
    mass s (residual short n s D A) ≤ mass s (live short n s D T A) + 1 +
      (1/(costDiv short:ℝ)) * (1/3 + mass 0 (sources n s D)) := by
  classical
  let R := residual short n s D A
  let V := live short n s D T A
  let U := R \ V
  let E := U.filter fun p => ∃ q, Key n s T p q
  have hi : s+D < n := by omega
  have pd : ∀ p ∈ U, p ≤ D := by
    intro p hp
    have a := (mem_filter.mp (mem_sdiff.mp hp).1).1
    exact (mem_Icc.mp (mem_filter.mp (mem_filter.mp a).1).1).2
  have tiny : mass s (U \ E) ≤ 1 := by
    apply low (by omega : 2 ≤ T) (by omega) big np
    intro p hp
    obtain ⟨u,v⟩ := mem_sdiff.mp hp
    exact ⟨(pd p u).trans dt,fun q h => v (mem_filter.mpr ⟨u,q,h⟩)⟩
  have ex : ∀ p ∈ E, ∃ q, q ∈ insert 3 (sources n s D) ∧ costDiv short*q ≤ s+p ∧
      ∃ k : ℕ, T < q^k ∧ q^k ∣ n-(s+p) := by
    intro p hp
    obtain ⟨u,q,key⟩ := mem_filter.mp hp
    obtain ⟨r,v⟩ := mem_sdiff.mp u
    exact ⟨q,backward G hs even hi r key fun a => v (mem_filter.mpr ⟨r,a⟩)⟩
  choose! f hf using ex
  have inj : Set.InjOn f (E : Set ℕ) := by
    intro p hp r hr e
    have a := (hf p hp).2.2
    rw [e] at a
    exact separated (by omega : s+T < n) ((pd p (mem_filter.mp hp).1).trans dt)
      ((pd r (mem_filter.mp hr).1).trans dt) a (hf r hr).2.2
  have cap : mass s E ≤ (1/(costDiv short:ℝ)) * (1/3 + mass 0 (sources n s D)) := by
    have eq : mass 0 (insert 3 (sources n s D)) = 1/3 + mass 0 (sources n s D) := by
      have ne : 3 ∉ sources n s D := fun h => by
        have := mem_Icc.mp (mem_filter.mp h).1
        omega
      unfold mass
      rw [sum_insert ne]
      norm_num
    rw [← eq,mass,mass,mul_sum]
    apply sum_le_sum_of_injOn f inj (image_subset_iff.mpr (fun p hp => (hf p hp).1))
    · intro p hp
      have fp : 0 < f p := by
        rcases mem_insert.mp (hf p hp).1 with a | b
        · omega
        · exact (mem_filter.mp b).2.1.pos
      have cp : 0 < costDiv short := by cases short <;> decide
      rw [zero_add,one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hf p hp).2.1)
    · intros; positivity
  have e1 : mass s U + mass s V = mass s R := by
    unfold mass
    exact sum_sdiff (show V ⊆ R from filter_subset _ _)
  have e2 : mass s (U \ E) + mass s E = mass s U := by
    unfold mass
    exact sum_sdiff (show E ⊆ U from filter_subset _ _)
  change mass s R ≤ mass s V + _ + _
  linarith

/-- Both windows work simultaneously, for prime powers exceeding any
fixed power of the probe cutoff. -/
theorem transfer (K : ℕ) (hk : 0 < K) (C : ℝ) :
    ∃ a N : ℕ, 0 < a ∧ ∀ n ≥ N, ∀ A, Greedy true n A →
      ∃ s ≤ 1, 2 ∣ n-s ∧
      let D := (Nat.log 2 n)^a
      3 ≤ D ∧ s+D < n ∧ ∀ short : Bool,
        C < weight n A + mass s (live short n s D (D^K) A) := by
  obtain ⟨a,N,ha,h⟩ := source_growth (400*C + 22000)
  obtain ⟨M,v⟩ := height_eventually (a*K) (by positivity)
  refine ⟨a,max N M,ha,?_⟩
  intro n hn A G
  let s := n%2
  let D := (Nat.log 2 n)^a
  have hs : s ≤ 1 := by unfold s; omega
  have even : 2 ∣ n-s := by unfold s; omega
  obtain ⟨lo,hi,t⟩ := h n (by omega) s hs
  obtain ⟨np,big⟩ := v n (by omega) s hs
  rw [pow_mul] at np big
  refine ⟨s,hs,even,lo,hi,?_⟩
  intro short
  have gap := account short G hs lo hi
  have paid := residual_charge short G hi
  have dt : D ≤ D^K := Nat.le_self_pow hk.ne' _
  have cap := missing (short := short) G hs even lo dt np big
  have u : 0 ≤ mass s (live short n s D (D^K) A) := by unfold mass; positivity
  have z : 0 ≤ mass 0 (sources n s D) := by unfold mass; positivity
  unfold D at *
  cases short <;> norm_num [rate,costDiv] at gap cap <;> linarith only [gap,paid,cap,t,u,z]

/-- The four-return alternative has no exceptional earlier-owner case. -/
theorem later_of_live {n s D T p : ℕ} {A : Finset ℕ} (h : p ∈ live true n s D T A) :
    ∃ q, Key n s T p q ∧ Later n s p q A := by
  classical
  obtain ⟨q,key,u⟩ := (mem_filter.mp h).2
  exact ⟨q,key,u.resolve_right (by simp)⟩

end Erdos460.PowerWindow
#print axioms Erdos460.PowerWindow.transfer
#print axioms Erdos460.PowerWindow.later_of_live
