import Reuse

namespace Erdos460.Reuse

def overlap (n M : Nat) (xs ys : List Nat) :=
  Nat.gcd (join (hit n M) xs) (join (hit n M) ys)

def envelope (M : Nat) (xs ys : List Nat) :=
  join (fun a => Nat.gcd M (join (fun b => a-b) ys)) xs

/-- At a fixed endpoint retain the row-specific hit inside the outer join. -/
theorem exact_overlap {M n : Nat} (hm : 0 < M) (xs ys : List Nat)
    (sep : ∀ a ∈ xs, ∀ b ∈ ys, b < a) (bd : ∀ a ∈ xs, a ≤ n) :
    overlap n M xs ys =
      join (fun a => Nat.gcd (hit n M a) (join (fun b => a-b) ys)) xs := by
  have pos : 0 < join (hit n M) xs :=
    Nat.pos_of_dvd_of_pos (join_dvd fun _ _ => Nat.gcd_dvd_left _ _) hm
  unfold overlap
  apply Nat.dvd_antisymm
  · apply detect pos
    intro a ha
    rw [Nat.gcd_comm, row hm (bd a ha) (sep a ha)]
    exact dvd_join (fun x => Nat.gcd (hit n M x) (join (fun b => x-b) ys)) ha
  · apply join_dvd
    intro a ha
    change Nat.gcd (hit n M a) (join (fun b => a-b) ys) ∣ _
    rw [← row hm (bd a ha) (sep a ha)]
    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (dvd_join _ ha))
      (Nat.gcd_dvd_left _ _)

/-- No smaller divisibility budget works uniformly, even arbitrarily far out.
Each row can be saturated on its own progression. -/
theorem uniform_iff {M : Nat} (hm : 0 < M) (xs ys : List Nat)
    (sep : ∀ a ∈ xs, ∀ b ∈ ys, b < a) (cut B : Nat) :
    (∀ n, cut ≤ n → (∀ a ∈ xs, a ≤ n) → overlap n M xs ys ∣ B) ↔
      envelope M xs ys ∣ B := by
  constructor
  · intro h
    apply join_dvd
    intro a ha
    let t := cut + xs.sum
    let n := a + t*M
    have le : t ≤ t*M := by simpa using Nat.mul_le_mul_left t hm
    have all : ∀ b ∈ xs, b ≤ n := by
      intro b hb
      have aux (l : List Nat) (x : Nat) (hx : x ∈ l) : x ≤ l.sum := by
        induction l with
        | nil => simp at hx
        | cons y l ih =>
          rw [List.sum_cons]
          rcases List.mem_cons.mp hx with rfl|hl
          · omega
          · have := ih hl; omega
      have := aux xs b hb
      dsimp only [n,t] at *
      omega
    have budget := h n (by dsimp only [n,t] at *; omega) all
    rw [exact_overlap hm xs ys sep all] at budget
    have top : hit n M a = M := by
      unfold hit n
      rw [Nat.add_sub_cancel_left]
      exact Nat.gcd_eq_left (Nat.dvd_mul_left _ _)
    have j := dvd_join (fun x => Nat.gcd (hit n M x) (join (fun b => x-b) ys)) ha
    simp only [top] at j
    exact Nat.dvd_trans j budget
  · intro h n _ bd
    rw [exact_overlap hm xs ys sep bd]
    apply Nat.dvd_trans _ h
    apply join_dvd
    intro a ha
    apply Nat.dvd_trans _ (dvd_join (fun x => Nat.gcd M (join (fun b => x-b) ys)) ha)
    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _)

/-- Difference multiplicities are counted only once. -/
example : envelope 4 [4,3] [2,1] = 2 := by decide

#print axioms exact_overlap
#print axioms uniform_iff
end Erdos460.Reuse
