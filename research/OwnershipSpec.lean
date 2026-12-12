import Init
namespace Erdos460Spec
/-- Anchored offset schedule, with rejection witnessed by an earlier prime owner. -/
def Schedule (n : Nat) (S : Nat → Prop) : Prop :=
  S 0 ∧ (∀ a, S a → a < n) ∧
  (∀ a b p, S a → S b → p > 1 → p ∣ n-a → p ∣ n-b → a = b) ∧
  (∀ d, 0 < d → d < n → ¬ S d → ∃ a p, S a ∧ a < d ∧ p > 1 ∧ p ∣ n-a ∧ p ∣ n-d)

theorem unique_schedule {n : Nat} {S T : Nat → Prop}
    (hs : Schedule n S) (ht : Schedule n T) : ∀ d, S d ↔ T d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    constructor
    · intro hd
      apply Classical.byContradiction
      intro hn
      have hpos : 0 < d := by
        by_cases h : d = 0
        · exact False.elim (hn (h ▸ ht.1))
        · omega
      obtain ⟨a,p,ha,had,hp,hpa,hpd⟩ := ht.2.2.2 d hpos (hs.2.1 d hd) hn
      have he := hs.2.2.1 a d p ((ih a had).mpr ha) hd hp hpa hpd
      omega
    · intro hd
      apply Classical.byContradiction
      intro hn
      have hpos : 0 < d := by
        by_cases h : d = 0
        · exact False.elim (hn (h ▸ hs.1))
        · omega
      obtain ⟨a,p,ha,had,hp,hpa,hpd⟩ := hs.2.2.2 d hpos (ht.2.1 d hd) hn
      have he := ht.2.2.1 a d p ((ih a had).mp ha) hd hp hpa hpd
      omega
/-- The owner is the unique selected offset whose translate contains p. -/
def Owns (n : Nat) (S : Nat → Prop) (p a : Nat) : Prop := S a ∧ p ∣ n-a

theorem owner_unique {n p a b : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hp : 1 < p) (ha : Owns n S p a) (hb : Owns n S p b) : a = b :=
  hs.2.2.1 a b p ha.1 hb.1 hp ha.2 hb.2

/-- Exact local transition: selection iff no earlier divisor collision. -/
theorem transition {n d : Nat} {S : Nat → Prop} (hs : Schedule n S)
    (hd : 0 < d) (hn : d < n) : S d ↔
      ¬ ∃ a p, Owns n S p a ∧ a < d ∧ 1 < p ∧ p ∣ n-d := by
  constructor
  · intro h ⟨a,p,ha,had,hp,hpd⟩
    have he := owner_unique hs hp ha ⟨h,hpd⟩
    omega
  · intro h
    apply Classical.byContradiction
    intro hnot
    obtain ⟨a,p,ha,had,hp,hpa,hpd⟩ := hs.2.2.2 d hd hn hnot
    exact h ⟨a,p,⟨ha,hpa⟩,had,hp,hpd⟩
/-- Well-founded greedy recursion, with the anchor at zero. -/
def Run (n d : Nat) : Prop :=
  d < n ∧ (d = 0 ∨ ¬ ∃ a, ∃ _h : a < d,
    Run n a ∧ ∃ p, 1 < p ∧ p ∣ n-a ∧ p ∣ n-d)
termination_by d

theorem run_schedule (n : Nat) (hn : 0 < n) : Schedule n (Run n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Run]; exact ⟨hn, Or.inl rfl⟩
  · intro a ha
    rw [Run] at ha
    exact ha.1
  · intro a b p ha hb hp hpa hpb
    rcases Nat.lt_trichotomy a b with hab | hab | hab
    · have hb' := hb
      rw [Run] at hb'
      rcases hb'.2 with hz | hno
      · omega
      · exact False.elim (hno ⟨a,hab,ha,p,hp,hpa,hpb⟩)
    · exact hab
    · have ha' := ha
      rw [Run] at ha'
      rcases ha'.2 with hz | hno
      · omega
      · exact False.elim (hno ⟨b,hab,hb,p,hp,hpb,hpa⟩)
  · intro d hd hdn hnot
    apply Classical.byContradiction
    intro hnone
    apply hnot
    rw [Run]
    refine ⟨hdn, Or.inr ?_⟩
    intro ⟨a,had,ha,p,hp,hpa,hpd⟩
    exact hnone ⟨a,p,ha,had,hp,hpa,hpd⟩

/-- Prime property in divisor form, independent of Mathlib imports. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ q, 1 < q → q ∣ p → q = p

/-- Every prime at most the anchor has an owner by its own translate. -/
theorem prime_acquired {n p : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hp : Prime p) (hpn : p ≤ n) :
    ∃ a, Owns n S p a ∧ a ≤ n-p := by
  have he : n-(n-p) = p := Nat.sub_sub_self hpn
  by_cases h : S (n-p)
  · exact ⟨n-p, ⟨h, by rw [he]; exact Nat.dvd_refl p⟩, Nat.le_refl _⟩
  · have hpos : 0 < n-p := by
      by_cases hz : n-p = 0
      · exact False.elim (h (hz ▸ hs.1))
      · omega
    obtain ⟨a,q,ha,had,hq,hqa,hqd⟩ := hs.2.2.2 (n-p) hpos (by have := hp.1; omega) h
    rw [he] at hqd
    have hqp := hp.2 q hq hqd
    subst q
    exact ⟨a,⟨ha,hqa⟩,Nat.le_of_lt had⟩

/-- Canonical run is the only schedule. -/
theorem canonical {n : Nat} {S : Nat → Prop} (hs : Schedule n S) :
    ∀ d, S d ↔ Run n d :=
  unique_schedule hs (run_schedule n (hs.2.1 0 hs.1))
#print axioms canonical
#print axioms prime_acquired
#print axioms run_schedule
#print axioms transition
#print axioms owner_unique
#print axioms unique_schedule
end Erdos460Spec
