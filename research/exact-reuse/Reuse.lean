import Init

namespace Erdos460.Reuse

/-- Join of all values, with the empty join equal to one. -/
def join (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | a :: as => Nat.lcm (f a) (join f as)

theorem join_dvd {f : Nat → Nat} {xs : List Nat} {t : Nat}
    (h : ∀ a ∈ xs, f a ∣ t) : join f xs ∣ t := by
  induction xs with
  | nil => exact Nat.one_dvd _
  | cons a as ih =>
    exact Nat.lcm_dvd (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem dvd_join (f : Nat → Nat) {xs : List Nat} {a : Nat} (h : a ∈ xs) :
    f a ∣ join f xs := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | ha
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih ha) (Nat.dvd_lcm_right _ _)

/-- A common divisor of d and the join is completely detected pairwise. -/
theorem detect {d t : Nat} {f : Nat → Nat} {xs : List Nat}
    (pos : 0 < join f xs) (h : ∀ a ∈ xs, Nat.gcd (f a) d ∣ t) :
    Nat.gcd (join f xs) d ∣ t := by
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_left (join f xs) d
  have kp : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [show k = 0 by omega, Nat.mul_zero] at hk
    omega
  apply Nat.dvd_of_mul_dvd_mul_right kp
  rw [← hk]
  apply join_dvd
  intro a ha
  have hd : f a ∣ d*k :=
    Nat.dvd_trans (dvd_join f ha) (by
      conv => lhs; rw [hk]
      exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_right _ _) _)
  exact Nat.dvd_trans (Nat.dvd_gcd_mul_iff_dvd_mul.mpr hd)
    (Nat.mul_dvd_mul_right (h a ha) _)

def hit (n M a : Nat) := Nat.gcd M (n-a)
def load (n M : Nat) (xs : List Nat) := (xs.map (hit n M)).prod

/-- Targets in decreasing order. Each row sees all earlier (smaller) offsets. -/
def charge (n M : Nat) : List Nat → Nat
  | [] => 1
  | a :: as => Nat.gcd (hit n M a) (join (fun b => a-b) as) * charge n M as

theorem row {n M a : Nat} {xs : List Nat} (hm : 0 < M) (ha : a ≤ n)
    (hs : ∀ b ∈ xs, b < a) :
    Nat.gcd (join (hit n M) xs) (hit n M a) =
      Nat.gcd (hit n M a) (join (fun b => a-b) xs) := by
  have pos : 0 < join (hit n M) xs := by
    have hd : join (hit n M) xs ∣ M := join_dvd fun _ _ => Nat.gcd_dvd_left _ _
    exact Nat.pos_of_dvd_of_pos hd hm
  have pg : 0 < join (fun b => a-b) xs := by
    clear pos
    induction xs with
    | nil => exact Nat.zero_lt_one
    | cons b bs ih =>
      exact Nat.lcm_pos (Nat.sub_pos_of_lt (hs b (by simp)))
        (ih fun c hc => hs c (by simp [hc]))
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (detect pos ?_)
    intro b hb
    have e : a-b = (n-b)-(n-a) := by specialize hs b hb; omega
    apply Nat.dvd_trans _ (dvd_join (fun c => a-c) hb)
    change _ ∣ a-b
    rw [e]
    exact Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right M (n-b)))
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right M (n-a)))
  · rw [Nat.gcd_comm (hit n M a) (join _ xs)]
    refine Nat.dvd_gcd (detect pg ?_) (Nat.gcd_dvd_right _ _)
    intro b hb
    apply Nat.dvd_trans _ (dvd_join (hit n M) hb)
    apply Nat.dvd_gcd
    · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · have e : n-b = (a-b)+(n-a) := by specialize hs b hb; omega
      rw [e]
      exact Nat.dvd_add (Nat.gcd_dvd_left _ _)
        (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))

/-- Exact cumulative reuse. No independence or distinct-owner hypothesis. -/
theorem exact_load {n M : Nat} (hm : 0 < M) (xs : List Nat)
    (ord : xs.Pairwise (· > ·)) (bd : ∀ a ∈ xs, a ≤ n) :
    load n M xs = join (hit n M) xs * charge n M xs := by
  induction xs with
  | nil => simp [load, join, charge]
  | cons a as ih =>
    obtain ⟨hs,ho⟩ := List.pairwise_cons.mp ord
    change hit n M a * load n M as = Nat.lcm (hit n M a) (join (hit n M) as) * _
    rw [ih ho (fun b hb => bd b (by simp [hb])), charge,
      ← row hm (bd a (by simp)) hs, Nat.gcd_comm (join _ as),
      ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.lcm_mul_gcd]

theorem cumulative {n M : Nat} (hm : 0 < M) (xs : List Nat)
    (ord : xs.Pairwise (· > ·)) (bd : ∀ a ∈ xs, a ≤ n) :
    load n M xs ∣ M * charge n M xs := by
  rw [exact_load hm xs ord bd]
  exact Nat.mul_dvd_mul_right (join_dvd fun _ _ => Nat.gcd_dvd_left _ _) _

/-- Splitting into bands loses exactly their common factor, with no
multiplicity from repeated witnesses inside either band. -/
theorem join_append (f : Nat → Nat) (xs ys : List Nat) :
    join f (xs ++ ys) = Nat.lcm (join f xs) (join f ys) := by
  apply Nat.dvd_antisymm
  · apply join_dvd
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Nat.dvd_trans (dvd_join f h) (Nat.dvd_lcm_left _ _)
    · exact Nat.dvd_trans (dvd_join f h) (Nat.dvd_lcm_right _ _)
  · exact Nat.lcm_dvd (join_dvd fun _ h => dvd_join f (List.mem_append.mpr (.inl h)))
      (join_dvd fun _ h => dvd_join f (List.mem_append.mpr (.inr h)))

theorem band_split {n M : Nat} (hm : 0 < M) (xs ys : List Nat)
    (ord : (xs ++ ys).Pairwise (· > ·)) (bd : ∀ a ∈ xs ++ ys, a ≤ n) :
    charge n M (xs ++ ys) =
      Nat.gcd (join (hit n M) xs) (join (hit n M) ys) *
        (charge n M xs * charge n M ys) := by
  obtain ⟨hx,hy,_⟩ := List.pairwise_append.mp ord
  have h := exact_load hm (xs ++ ys) ord bd
  have e : load n M (xs ++ ys) = load n M xs * load n M ys := by
    simp only [load, List.map_append, List.prod_append]
  rw [e, exact_load hm xs hx (fun a ha => bd a (List.mem_append.mpr (.inl ha))),
    exact_load hm ys hy (fun a ha => bd a (List.mem_append.mpr (.inr ha))),
    join_append] at h
  have pos (zs : List Nat) : 0 < join (hit n M) zs :=
    Nat.pos_of_dvd_of_pos (join_dvd fun _ _ => Nat.gcd_dvd_left _ _) hm
  apply Nat.eq_of_mul_eq_mul_left (Nat.lcm_pos (pos xs) (pos ys))
  rw [← h, ← Nat.mul_assoc (Nat.lcm _ _), Nat.lcm_mul_gcd]
  ac_rfl

/-- Sharpness at a single endpoint. Offsets dividing n reuse their
entire load if offset zero has already supplied the anchor n. -/
theorem anchor_saturation {n : Nat} (hn : 0 < n) (xs : List Nat)
    (ord : (xs ++ [0]).Pairwise (· > ·))
    (bd : ∀ a ∈ xs, a ≤ n) (hd : ∀ a ∈ xs, a ∣ n) :
    charge n n (xs ++ [0]) = xs.prod := by
  have eq : ∀ a ∈ xs, hit n n a = a := by
    intro a ha
    apply Nat.dvd_antisymm
    · have e : a = n-(n-a) := by specialize bd a ha; omega
      change Nat.gcd n (n-a) ∣ a
      conv => rhs; rw [e]
      exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    · exact Nat.dvd_gcd (hd a ha) (Nat.dvd_sub (hd a ha) (Nat.dvd_refl _))
  have j : join (hit n n) (xs ++ [0]) = n := by
    apply Nat.dvd_antisymm (join_dvd fun _ _ => Nat.gcd_dvd_left _ _)
    have h0 := dvd_join (hit n n) (xs := xs ++ [0]) (a := 0) (by simp)
    rw [show hit n n 0 = n by simp [hit]] at h0
    exact h0
  have h := exact_load (n := n) hn (xs ++ [0]) ord (by
    intro a ha
    rcases List.mem_append.mp ha with hx|hx
    · exact bd a hx
    · simp at hx; omega)
  have em : xs.map (hit n n) = xs := by
    exact (List.map_congr_left eq).trans (List.map_id _)
  rw [j, load, List.map_append, List.prod_append, em] at h
  apply Nat.eq_of_mul_eq_mul_left hn
  rw [← h, Nat.mul_comm n]
  simp [hit]

/-- Actual witnesses can be smaller than full hits. Only the chosen
factor is charged, even for overlapping, composite witnesses. -/
def witnessCharge (w : Nat → Nat) : List Nat → Nat
  | [] => 1
  | a :: as => Nat.gcd (w a) (join (fun b => a-b) as) * witnessCharge w as

theorem witness_budget {n M : Nat} (hm : 0 < M) (xs : List Nat)
    (ord : xs.Pairwise (· > ·)) (bd : ∀ a ∈ xs, a ≤ n)
    (w : Nat → Nat) (hw : ∀ a ∈ xs, w a ∣ M ∧ w a ∣ n-a) :
    (xs.map w).prod ∣ M * witnessCharge w xs := by
  suffices h : (xs.map w).prod ∣ join w xs * witnessCharge w xs from
    Nat.dvd_trans h (Nat.mul_dvd_mul_right (join_dvd fun a ha => (hw a ha).1) _)
  induction xs with
  | nil => simp [join, witnessCharge]
  | cons a as ih =>
    obtain ⟨hs,ho⟩ := List.pairwise_cons.mp ord
    have ht : ∀ b ∈ as, w b ∣ M ∧ w b ∣ n-b := fun b hb => hw b (by simp [hb])
    have ha := (hw a (by simp)).2
    have hab := bd a (by simp)
    have hp : 0 < join w as := Nat.pos_of_dvd_of_pos (join_dvd fun b hb => (ht b hb).1) hm
    have hd : Nat.gcd (w a) (join w as) ∣ Nat.gcd (w a) (join (fun b => a-b) as) := by
      apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      rw [Nat.gcd_comm]
      apply detect hp
      intro b hb
      apply Nat.dvd_trans _ (dvd_join (fun c => a-c) hb)
      change _ ∣ a-b
      rw [show a-b = (n-b)-(n-a) by specialize hs b hb; omega]
      exact Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (ht b hb).2)
        (Nat.dvd_trans (Nat.gcd_dvd_right _ _) ha)
    simp only [List.map_cons, List.prod_cons, join, witnessCharge]
    apply Nat.dvd_trans (Nat.mul_dvd_mul_left (w a) (ih ho (fun b hb => bd b (by simp [hb])) ht))
    rw [← Nat.mul_assoc, ← Nat.lcm_mul_gcd (w a) (join w as),
      Nat.mul_assoc (Nat.lcm _ _)]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right hd _)

#print axioms witness_budget

example : charge 60 60 [] = 1 := by decide
example : charge 60 60 [2] = 1 := by decide
example : charge 60 60 [6,4,2] = 4 := by decide
example : charge 60 60 [6,4,2,0] = 48 := by decide
example : charge 60 2 [10,8,6,4,2] = 16 := by decide
example : charge 9699690 (9699690-31) [149,89] = 1 := by decide

#print axioms detect
#print axioms row
#print axioms exact_load
#print axioms cumulative
#print axioms band_split
#print axioms anchor_saturation
end Erdos460.Reuse
