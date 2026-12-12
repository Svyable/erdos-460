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
namespace CausalCut
def Compatible (n : Nat) (xs : List Nat) : Prop :=
  xs.Pairwise (fun a b => Nat.Coprime (n-a) (n-b))
theorem scan_compatible (n : Nat) (used todo : List Nat)
    (h : Compatible n used) : Compatible n (scan n used todo) := by
  induction todo generalizing used with
  | nil => exact h
  | cons b bs ih =>
    simp only [scan]
    split
    next ht =>
      apply ih
      unfold Compatible
      apply List.pairwise_cons.mpr
      constructor
      · simpa only [List.all_eq_true, decide_eq_true_eq] using ht
      · exact h
    next => exact ih used h
theorem unique_divisor (n : Nat) (xs : List Nat)
    (h : Compatible n xs) (p : Nat) (hp : 2 ≤ p) :
    ∀ a ∈ xs, ∀ b ∈ xs, p ∣ n-a → p ∣ n-b → a = b := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have hh := List.pairwise_cons.mp h
    intro a ha b hb hpa hpb
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · rfl
      · have hd := Nat.dvd_gcd hpa hpb
        rw [hh.1 b hb] at hd
        have := Nat.le_of_dvd (by decide : 0 < 1) hd
        omega
    · rcases hb with rfl | hb
      · have hd := Nat.dvd_gcd hpb hpa
        rw [hh.1 a ha] at hd
        have := Nat.le_of_dvd (by decide : 0 < 1) hd
        omega
      · exact ih hh.2 a ha b hb hpa hpb
#print axioms scan_compatible
#print axioms unique_divisor
end CausalCut
namespace CausalCut
theorem anchored_unique (n : Nat) (todo : List Nat) (p : Nat)
    (hp : 2 ≤ p) (hpn : p ∣ n) :
    ∀ a ∈ scan n [0] todo, p ∣ n-a → a = 0 := by
  have hc : Compatible n [0] := by simp [Compatible]
  intro a ha hd
  exact unique_divisor n _ (scan_compatible n [0] todo hc) p hp
    a ha 0 (scan_preserves n [0] todo 0 (by simp)) hd (by simpa using hpn)
theorem persistent_unique_witness (n : Nat) (used bs : List Nat) (b : Nat)
    (hb : b < n) (h : ¬ Fresh n b used) (hc : Compatible n used) :
    ∃ c ∈ used, ∃ g : Nat, 2 ≤ g ∧ g ∣ n-b ∧ g ∣ n-c ∧
      c ∈ scan n used (b :: bs) ∧
      ∀ x ∈ scan n used (b :: bs), g ∣ n-x → x = c := by
  obtain ⟨c, hm, g, hg, hd, he, hs⟩ := scan_rejection n used bs b hb h
  exact ⟨c, hm, g, hg, hd, he, hs, fun x hx hdx =>
    unique_divisor n _ (scan_compatible n used (b::bs) hc) g hg x hx c hs hdx he⟩
#print axioms anchored_unique
#print axioms persistent_unique_witness
end CausalCut
