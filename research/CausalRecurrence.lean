import Init

namespace Erdos460Causal

/-- Strict anchored acceptance rule in offset coordinates. -/
def Greedy (n : Nat) (B : Nat → Prop) : Prop :=
  ∀ d, 0 < d → d < n →
    (B d ↔ Nat.Coprime (n-d) n ∧
      ∀ a, 0 < a → a < d → B a → Nat.Coprime (n-d) (n-a))

/-- A candidate interacts with an earlier mark only through the gap. -/
theorem gap_coprime {n a d : Nat} (had : a ≤ d) (hdn : d ≤ n) :
    Nat.Coprime (n-d) (n-a) ↔ Nat.Coprime (n-d) (d-a) := by
  unfold Nat.Coprime
  have h := Nat.gcd_sub_self_right (m := n-d) (n := n-a) (by omega)
  rw [show n-a-(n-d) = d-a by omega] at h
  rw [h]

/-- One arithmetic integer encodes all previous causal gaps, anchor included. -/
def gapProduct (d : Nat) (history : List Nat) : Nat :=
  d * (history.map (fun a => d-a)).prod

theorem coprime_prod (m : Nat) (l : List Nat) :
    Nat.Coprime m l.prod ↔ ∀ x ∈ l, Nat.Coprime m x := by
  induction l with
  | nil => simp [Nat.Coprime]
  | cons a l ih =>
    simp only [List.prod_cons, Nat.coprime_mul_iff_right, ih, List.mem_cons]
    constructor
    · intro ⟨ha, hl⟩ x hx
      cases hx with
      | inl h => exact h ▸ ha
      | inr h => exact hl x h
    · intro h
      exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

theorem gap_product_iff {n d : Nat} {history : List Nat}
    (hdn : d ≤ n) (h : ∀ a ∈ history, a ≤ d) :
    Nat.Coprime (n-d) (gapProduct d history) ↔
      Nat.Coprime (n-d) n ∧
        ∀ a ∈ history, Nat.Coprime (n-d) (n-a) := by
  unfold gapProduct
  rw [Nat.coprime_mul_iff_right, coprime_prod]
  have hanchor := gap_coprime (a := 0) (by omega : 0 ≤ d) hdn
  simp only [Nat.sub_zero] at hanchor
  constructor
  · intro ⟨hc, hh⟩
    refine ⟨hanchor.mpr hc, ?_⟩
    intro a ha
    exact (gap_coprime (h a ha) hdn).mpr (hh (d-a) (List.mem_map.mpr ⟨a,ha,rfl⟩))
  · intro ⟨hc, hh⟩
    refine ⟨hanchor.mp hc, ?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (gap_coprime (h a ha) hdn).mp (hh a ha)

/-- No factorization, no oracle, and no free choice of a cover.
The state holds exactly the previously accepted offsets, newest first. -/
def scan (n : Nat) : Nat → List Nat
  | 0 => []
  | d+1 =>
    let history := scan n d
    if d+1 < n ∧ Nat.Coprime (n-(d+1)) (gapProduct (d+1) history)
    then (d+1) :: history
    else history

theorem scan_bounds (n D : Nat) : ∀ a ∈ scan n D, 0 < a ∧ a ≤ D ∧ a < n := by
  induction D with
  | zero => simp [scan]
  | succ D ih =>
    intro a ha
    simp only [scan] at ha
    split at ha
    · rename_i h
      rcases List.mem_cons.mp ha with he | hm
      · omega
      · have := ih a hm
        omega
    · have := ih a ha
      omega

theorem scan_old {n D a : Nat} (ha : a ≤ D) :
    a ∈ scan n (D+1) ↔ a ∈ scan n D := by
  simp only [scan]
  split
  · rw [List.mem_cons]
    constructor
    · intro h
      rcases h with h | h
      · omega
      · exact h
    · exact Or.inr
  · rfl

theorem scan_prefix {n D E a : Nat} (hDE : D ≤ E) (ha : a ≤ D) :
    a ∈ scan n E ↔ a ∈ scan n D := by
  induction E with
  | zero =>
    have : D = 0 := by omega
    subst D
    rfl
  | succ E ih =>
    by_cases he : D = E+1
    · subst D
      rfl
    · exact (scan_old (by omega : a ≤ E)).trans (ih (by omega))

theorem scan_new {n d : Nat} (hd : 0 < d) (hdn : d < n) :
    d ∈ scan n d ↔ Nat.Coprime (n-d) (gapProduct d (scan n (d-1))) := by
  cases d with
  | zero => omega
  | succ d =>
    simp only [scan, Nat.add_sub_cancel, hdn, true_and]
    split
    · rename_i h
      exact iff_of_true (by simp) h
    · rename_i h
      apply iff_of_false
      · intro hm
        have := scan_bounds n d (d+1) hm
        omega
      · exact h

/-- Kernel-checked refinement from the executable recurrence to the
exact full strict greedy specification. -/
theorem scan_greedy (n : Nat) : Greedy n (fun d => d ∈ scan n (n-1)) := by
  intro d hd hdn
  change d ∈ scan n (n-1) ↔ Nat.Coprime (n-d) n ∧
    ∀ a, 0 < a → a < d → a ∈ scan n (n-1) → Nat.Coprime (n-d) (n-a)
  rw [scan_prefix (by omega : d ≤ n-1) (by omega : d ≤ d),
    scan_new hd hdn, gap_product_iff (by omega : d ≤ n)
      (fun a ha => by have := scan_bounds n (d-1) a ha; omega)]
  constructor
  · intro ⟨hc, hh⟩
    refine ⟨hc, ?_⟩
    intro a ha had hm
    exact hh a ((scan_prefix (by omega : d-1 ≤ n-1) (by omega : a ≤ d-1)).mp hm)
  · intro ⟨hc, hh⟩
    refine ⟨hc, ?_⟩
    intro a ha
    obtain ⟨ha0, hal, _⟩ := scan_bounds n (d-1) a ha
    exact hh a ha0 (by omega)
      ((scan_prefix (by omega : d-1 ≤ n-1) hal).mpr ha)

/-- Any purported greedy trajectory agrees with the executable one at
every strict offset; a cheap but non-realizable cover cannot substitute. -/
theorem greedy_unique {n : Nat} {B C : Nat → Prop}
    (hB : Greedy n B) (hC : Greedy n C) :
    ∀ d, 0 < d → d < n → (B d ↔ C d) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd hdn
    rw [hB d hd hdn, hC d hd hdn]
    constructor
    · intro ⟨hc, hh⟩
      exact ⟨hc, fun a ha had hm => hh a ha had ((ih a had ha (by omega)).mpr hm)⟩
    · intro ⟨hc, hh⟩
      exact ⟨hc, fun a ha had hm => hh a ha had ((ih a had ha (by omega)).mp hm)⟩

/-- Exact canonical rational weight: no analytic surrogate. -/
def weight (n : Nat) : Rat :=
  ((scan n (n-1)).map (fun (a : Nat) => if h : a = 0 then 0 else Rat.normalize 1 a h)).sum

/-- The two winning shapes are definitions, never assumed as theorems. -/
def Diverges : Prop :=
  ∀ C : Rat, ∃ N : Nat, ∀ n : Nat, N ≤ n → C < weight n

def BoundedSubsequence : Prop :=
  ∃ C : Rat, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ weight n ≤ C

/-- The scan never counts an offset twice. -/
theorem scan_nodup (n D : Nat) : (scan n D).Nodup := by
  induction D with
  | zero => simp [scan]
  | succ D ih =>
    simp only [scan]
    split
    · rw [List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hm
      have := scan_bounds n D (D+1) hm
      omega
    · exact ih

/-- A positive result and a bounded countersequence are exact negations,
not different asymptotic questions. Rational thresholds suffice for the
rational-valued executable weight. -/
theorem not_diverges_iff : ¬ Diverges ↔ BoundedSubsequence := by
  classical
  unfold Diverges BoundedSubsequence
  constructor
  · intro h
    apply Classical.byContradiction
    intro hno
    apply h
    intro C
    apply Classical.byContradiction
    intro hC
    apply hno
    refine ⟨C, ?_⟩
    intro N
    apply Classical.byContradiction
    intro hn
    apply hC
    refine ⟨N, ?_⟩
    intro n hnN
    apply Classical.byContradiction
    intro hlt
    exact hn ⟨n,hnN,Rat.not_lt.mp hlt⟩
  · intro ⟨C,hC⟩ hd
    obtain ⟨N,hN⟩ := hd C
    obtain ⟨n,hn,hw⟩ := hC N
    exact (Rat.not_lt.mpr hw) (hN n hn)

/-- Shifting a mark by a multiple of a gap product preserves its
coprimality bit; unlike a global primorial condition, this is local. -/
theorem coprime_shift {m g M : Nat} (h : g ∣ M) :
    Nat.Coprime (m+M) g ↔ Nat.Coprime m g := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm (m+M) g, Nat.gcd_comm m g, Nat.gcd_rec g (m+M), Nat.gcd_rec g m]
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.add_zero, Nat.mod_mod]

/-- Only prime support matters: a multiple of every prime factor of
the gap product suffices, even if the gap product has high powers. -/
theorem coprime_shift_pow {m g M k : Nat} (h : g ∣ M^k) :
    Nat.Coprime (m+M) g ↔ Nat.Coprime m g := by
  constructor
  · intro hc
    apply Nat.gcd_eq_one_iff.mpr
    intro r hrm hrg
    have hrc : Nat.Coprime r (m+M) := (hc.symm).coprime_dvd_left hrg
    have hrM : Nat.Coprime r M := by
      apply Nat.gcd_eq_one_iff.mpr
      intro t htr htM
      exact Nat.gcd_eq_one_iff.mp hrc t htr (Nat.dvd_add (Nat.dvd_trans htr hrm) htM)
    exact (hrM.pow_right k).eq_one_of_dvd (Nat.dvd_trans hrg h)
  · intro hc
    apply Nat.gcd_eq_one_iff.mpr
    intro r hrm hrg
    have hrc : Nat.Coprime r m := (hc.symm).coprime_dvd_left hrg
    have hrM : Nat.Coprime r M := by
      apply Nat.gcd_eq_one_iff.mpr
      intro t htr htM
      have ht := Nat.dvd_sub (Nat.dvd_trans htr hrm) htM
      rw [Nat.add_sub_cancel] at ht
      exact Nat.gcd_eq_one_iff.mp hrc t htr ht
    exact (hrM.pow_right k).eq_one_of_dvd (Nat.dvd_trans hrg h)

/-- Exact asymmetric replay certificate. At accepted offsets preserve
all prime support by a power-divisibility constraint. At rejected offsets it is
enough to preserve a single actual common divisor. No fake selection,
arbitrary assignment of owners, or assumption about later offsets.
A modulus satisfying these constraints repeats the actual prefix. -/
theorem scan_replay {n D M : Nat} (hD : D < n)
    (hcert : ∀ d, 0 < d → d ≤ D →
      let g := gapProduct d (scan n (d-1))
      if Nat.Coprime (n-d) g then ∃ k, g ∣ M^k
      else ∃ r, 1 < r ∧ r ∣ (n-d) ∧ r ∣ g ∧ r ∣ M) :
    scan (n+M) D = scan n D := by
  induction D with
  | zero => rfl
  | succ D ih =>
    have hprev : scan (n+M) D = scan n D :=
      ih (by omega) (fun d hd hle => hcert d hd (by omega))
    have hc := hcert (D+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hc
    simp only [scan, hprev, show D+1 < n+M by omega, hD, true_and]
    rw [show n+M-(D+1) = (n-(D+1))+M by omega]
    by_cases h : Nat.Coprime (n-(D+1)) (gapProduct (D+1) (scan n D))
    · simp only [ite_eq_left h] at hc
      obtain ⟨k,hk⟩ := hc
      rw [ite_eq_left h, ite_eq_left ((coprime_shift_pow hk).mpr h)]
    · simp only [ite_eq_right h] at hc
      obtain ⟨r,hr,hrm,hrg,hrM⟩ := hc
      have hneg : ¬ Nat.Coprime (n-(D+1)+M) (gapProduct (D+1) (scan n D)) := by
        intro hh
        have hg := Nat.dvd_gcd (Nat.dvd_add hrm hrM) hrg
        rw [hh.gcd_eq_one] at hg
        have := Nat.le_of_dvd (by decide : 0 < 1) hg
        omega
      rw [ite_eq_right h, ite_eq_right hneg]

-- Kernel-evaluated controls, newest accepted offset first.
example : scan 14 11 = [9,5,3,1] := by decide
example : scan 2 100 = [1] := by decide
example : scan 1 10 = [] := by decide
example : scan 10 3 = scan 4 3 := by decide

end Erdos460Causal

#print axioms Erdos460Causal.gap_coprime
#print axioms Erdos460Causal.coprime_prod
#print axioms Erdos460Causal.gap_product_iff
#print axioms Erdos460Causal.scan_bounds
#print axioms Erdos460Causal.scan_old
#print axioms Erdos460Causal.scan_prefix
#print axioms Erdos460Causal.scan_new
#print axioms Erdos460Causal.scan_greedy
#print axioms Erdos460Causal.greedy_unique

#print axioms Erdos460Causal.scan_nodup
#print axioms Erdos460Causal.not_diverges_iff
#print axioms Erdos460Causal.coprime_shift
#print axioms Erdos460Causal.scan_replay

#print axioms Erdos460Causal.coprime_shift_pow
