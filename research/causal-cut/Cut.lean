import Init
namespace CausalCut
def Fresh (n b : Nat) (used : List Nat) : Prop :=
  ∀ c ∈ used, Nat.Coprime (n-b) (n-c)
def NoWitness (n b : Nat) (used : List Nat) : Prop :=
  ∀ c ∈ used, ∀ g : Nat, 2 ≤ g → g ∣ n-b → ¬ g ∣ n-c
theorem fresh_iff (n b : Nat) (used : List Nat) (hb : b < n) :
    Fresh n b used ↔ NoWitness n b used := by
  constructor
  · intro h c hc g hg hd he
    have hh := Nat.dvd_gcd hd he
    rw [h c hc] at hh
    have := Nat.le_of_dvd (by decide : 0 < 1) hh
    omega
  · intro h c hc
    apply Classical.byContradiction
    intro hn
    let g := Nat.gcd (n-b) (n-c)
    have hg : g ≠ 1 := hn
    have hp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    exact h c hc g (by omega) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
/-- A newly acquired divisor cannot have appeared at an earlier owner. -/
theorem new_disjoint (n b : Nat) (used : List Nat)
    (h : Fresh n b used) (hb : b < n) (g : Nat)
    (hg : 2 ≤ g) (hd : g ∣ n-b) :
    ∀ c ∈ used, ¬ g ∣ n-c :=
  fun c hc => (fresh_iff n b used hb).mp h c hc g hg hd
#print axioms fresh_iff
#print axioms new_disjoint
end CausalCut
namespace CausalCut
def scan (n : Nat) (used : List Nat) : List Nat → List Nat
  | [] => used
  | b :: bs => if used.all (fun c => decide (Nat.Coprime (n-b) (n-c)))
               then scan n (b :: used) bs else scan n used bs
theorem scan_preserves (n : Nat) (used todo : List Nat) (c : Nat)
    (hc : c ∈ used) : c ∈ scan n used todo := by
  induction todo generalizing used with
  | nil => exact hc
  | cons b bs ih =>
    simp only [scan]
    split
    · exact ih (b :: used) (by simp [hc])
    · exact ih used hc
theorem scan_rejection (n : Nat) (used bs : List Nat) (b : Nat)
    (hb : b < n) (h : ¬ Fresh n b used) :
    ∃ c ∈ used, ∃ g : Nat, 2 ≤ g ∧ g ∣ n-b ∧ g ∣ n-c ∧
      c ∈ scan n used (b :: bs) := by
  have hw : ¬ NoWitness n b used := fun hn => h ((fresh_iff n b used hb).mpr hn)
  apply Classical.byContradiction
  intro hn
  apply hw
  intro c hc g hg hd he
  exact hn ⟨c, hc, g, hg, hd, he, scan_preserves n used (b::bs) c hc⟩
#print axioms scan_preserves
#print axioms scan_rejection
end CausalCut
namespace CausalCut
theorem scan_cover (n : Nat) (used todo : List Nat)
    (hbound : ∀ b ∈ todo, b < n) :
    ∀ b ∈ todo, b ∈ scan n used todo ∨
      ∃ c ∈ scan n used todo, ∃ g : Nat,
        2 ≤ g ∧ g ∣ n-b ∧ g ∣ n-c := by
  induction todo generalizing used with
  | nil => simp
  | cons a tail ih =>
    intro b hb
    have ht : ∀ x ∈ tail, x < n := fun x hx => hbound x (by simp [hx])
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · by_cases h : used.all (fun c => decide (Nat.Coprime (n-b) (n-c))) = true
      · left
        simp only [scan, h, ite_true]
        exact scan_preserves n (b::used) tail b (by simp)
      · right
        have hf : ¬ Fresh n b used := by
          intro hf
          apply h
          simp only [List.all_eq_true, decide_eq_true_eq]
          exact hf
        obtain ⟨c, _, g, hg, hd, he, hc⟩ :=
          scan_rejection n used tail b (hbound b (by simp)) hf
        exact ⟨c,hc,g,hg,hd,he⟩
    · simp only [scan]
      split
      · exact ih (a::used) ht b hb
      · exact ih used ht b hb
#print axioms scan_cover
end CausalCut
