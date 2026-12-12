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
#print axioms transition
#print axioms owner_unique
#print axioms unique_schedule
end Erdos460Spec
