import OwnerDeficiencyCore
import SupportDeadlines

namespace Erdos460.OwnerDeficiencyWitness
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts
open Erdos460.PrimeReuseCore Erdos460.OwnerDeficiencyCore Erdos460.SupportDeadlines

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def selected116 : List Nat :=
  [0,1,3,5,7,9,13,15,19,25,27,33,37,43,45,49,55,57,63,69,73,75,85,97,99,105,115]

theorem greedy116 : Greedy 116 (fun a => a∈selected116) := by
  apply greedy_of_finite_check
  · intro d hd hs
    have h : ∀ x∈selected116, x<116 := by decide
    have := h d hs
    omega
  · decide

noncomputable def tau116 := owner 116 (fun a => a∈selected116)

theorem owner_times : tau116 3=5 ∧ tau116 5=1 ∧ tau116 7=25 := by
  exact ⟨(owner_spec greedy116 prime3 (by decide : 5<116)).mpr ⟨by decide,by decide⟩,
    (owner_spec greedy116 prime5 (by decide : 1<116)).mpr ⟨by decide,by decide⟩,
    (owner_spec greedy116 prime7 (by decide : 25<116)).mpr ⟨by decide,by decide⟩⟩

def rows : List Row :=
  [(7,1),(11,1),(11,3),(11,5),(11,7),(17,1),(17,3),(19,1),(19,3),(31,0)]
def smallOwner (q : Nat) : Nat := if q=3 then 5 else if q=5 then 1 else 25
def smallPrime (q : Nat) : Prop := q=3 ∨ q=5 ∨ q=7
instance (q : Nat) : Decidable (smallPrime q) := by unfold smallPrime; infer_instance

theorem smallOwner_eq {q : Nat} (hq : smallPrime q) : tau116 q=smallOwner q := by
  obtain ⟨h3,h5,h7⟩ := owner_times
  rcases hq with rfl|rfl|rfl
  · simpa [smallOwner] using h3
  · simpa [smallOwner] using h5
  · simpa [smallOwner] using h7

theorem smallPrime_is_prime {q : Nat} (hq : smallPrime q) : Prime q := by
  rcases hq with rfl|rfl|rfl
  · exact prime3
  · exact prime5
  · exact prime7

theorem smallPrime_exhaustive {q : Nat} {r : Row} (hr : r∈rows)
    (hq : Prime q) (hdiv : q∣cofactor 116 r.1 r.2) : smallPrime q := by
  have hrow : ∀ r∈rows, 0<cofactor 116 r.1 r.2 ∧
      cofactor 116 r.1 r.2<16 ∧
      cofactor 116 r.1 r.2 ∈ [15,9,7,5,3] := by decide
  have h := hrow r hr
  have hle := Nat.le_of_dvd h.1 hdiv
  have htable : ∀ v : Fin 16,
      1<v.val → (∀ d : Fin 16, d.val∣v.val → d.val=1 ∨ d.val=v.val) →
      (v.val∣15 ∨ v.val∣9 ∨ v.val∣7 ∨ v.val∣5 ∨ v.val∣3) →
      (v.val=3 ∨ v.val=5 ∨ v.val=7) := by decide
  have hcd : cofactor 116 r.1 r.2=15 ∨ cofactor 116 r.1 r.2=9 ∨
      cofactor 116 r.1 r.2=7 ∨ cofactor 116 r.1 r.2=5 ∨
      cofactor 116 r.1 r.2=3 := by simpa using h.2.2
  have hd : q∣15 ∨ q∣9 ∨ q∣7 ∨ q∣5 ∨ q∣3 := by
    rcases hcd with he|he|he|he|he
    · exact Or.inl (he ▸ hdiv)
    · exact Or.inr (Or.inl (he ▸ hdiv))
    · exact Or.inr (Or.inr (Or.inl (he ▸ hdiv)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (he ▸ hdiv))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (he ▸ hdiv))))
  exact htable ⟨q,by omega⟩ hq.1 (fun d hd => hq.2 d.val hd) hd

def E (r : Row) (q : Nat) : Bool :=
  decide (smallPrime q ∧ q≠r.1 ∧ q∣cofactor 116 r.1 r.2 ∧ 2<q ∧
    0<smallOwner q ∧ smallOwner q<hit 116 r.1 r.2 ∧ 1*q<r.1)

def O (r : Row) (b : Nat) : Bool :=
  [3,5,7].any (fun q => E r q && decide (smallOwner q=b))

theorem E_exact {r : Row} (hr : r∈rows) (q : Nat) :
    E r q=true ↔ Legal 116 2 1 tau116 r q := by
  unfold E Legal
  rw [decide_eq_true_eq]
  constructor
  · intro he
    have hq := he.1
    rw [smallOwner_eq hq]
    exact ⟨smallPrime_is_prime hq,he.2⟩
  · intro he
    have hq := smallPrime_exhaustive hr he.1 he.2.2.1
    rw [← smallOwner_eq hq]
    exact ⟨hq,he.2⟩

theorem O_exact {r : Row} (hr : r∈rows) (b : Nat) :
    O r b=true ↔ ∃ q, Legal 116 2 1 tau116 r q ∧ tau116 q=b := by
  unfold O
  rw [List.any_eq_true]
  constructor
  · rintro ⟨q,hq,h⟩
    have hh := (Bool.and_eq_true _ _ ▸ h)
    have hq' : smallPrime q := by simpa [smallPrime] using hq
    exact ⟨q,(E_exact hr q).mp hh.1,(smallOwner_eq hq').trans (of_decide_eq_true hh.2)⟩
  · rintro ⟨q,hq,he⟩
    have hs := smallPrime_exhaustive hr hq.1 hq.2.2.1
    refine ⟨q,by simpa [smallPrime] using hs,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨(E_exact hr q).mpr hq,(smallOwner_eq hs).symm.trans he⟩

def w (r : Row) : Nat := 128*r.1.log2/r.1
def c (b : Nat) : Nat := if b=5 then 176 else 0
def owners : List Nat := [1,5,25]
def afterPrime := eraseIncident E rows 7
def afterOwner := eraseIncident O afterPrime 5

theorem one_pass_not_terminal :
    afterOwner=[(11,5),(17,1),(19,1)] ∧
      (incident E afterOwner 5).length=3 := by decide

theorem mixed_trace : MixedPeel E O 3 w c owners rows [7,5] [] := by
  apply MixedPeel.primeStep rows 7 [5] [] (by decide) (by decide)
  change MixedPeel E O 3 w c owners afterPrime [5] []
  apply MixedPeel.ownerStep afterPrime 5 [5] [] (by decide) (by decide) (by decide)
  change MixedPeel E O 3 w c owners afterOwner [5] []
  apply MixedPeel.primeStep afterOwner 5 [] [] (by decide) (by decide)
  have he : eraseIncident E afterOwner 5=[] := by decide
  rw [he]
  exact MixedPeel.done []

/-- A genuine two-owner row shows that individually overloaded owners
do not imply positive maximum deficiency. Capacities are nonharmonic
and the row inventory is restricted, not the full asymptotic graph. -/
def balancedCap (b : Nat) : Nat := if b=1 ∨ b=5 then 18 else 0

theorem overlapping_owner_control :
    Terminal E O 0 w balancedCap owners [(7,1)] ∧
      AllCuts O [(7,1)] w balancedCap owners 0 := by
  constructor
  · constructor
    · intro q
      omega
    · intro b hb
      have hh : ∀ a∈owners, (incident O [(7,1)] a).length=0 ∨
          balancedCap a<rowSum w (incident O [(7,1)] a) := by decide
      exact hh b hb
  · intro pick
    have h1 : O (7,1) 1=true := by decide
    have h5 : O (7,1) 5=true := by decide
    have h25 : O (7,1) 25=false := by decide
    have hw : w (7,1)=36 := by decide
    have hc1 : balancedCap 1=18 := by decide
    have hc5 : balancedCap 5=18 := by decide
    cases hp : pick (7,1) <;>
      simp [deficit,capacity,neighbor,owners,sumBy,mass,hp,h1,h5,h25,hw,hc1,hc5]

#print axioms greedy116
#print axioms owner_times
#print axioms E_exact
#print axioms O_exact
#print axioms one_pass_not_terminal
#print axioms mixed_trace
#print axioms overlapping_owner_control
end Erdos460.OwnerDeficiencyWitness
