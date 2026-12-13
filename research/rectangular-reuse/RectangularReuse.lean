import AcquisitionFixedPoint

/-!
# Actual rectangular blocker reuse

Uses the merged strict anchored Greedy/owner interface, source
f1f50e81bb4cd59aa74103974ea60395b4770859, AcquisitionFixedPoint blob
8f72fe48981c6466fd41659726ad9fea33f56ea1.
No change of endpoint or offset convention. Offset zero is tested and
never reciprocally weighted. All witness rows lie in 0 < d < n.

The accompanying written CRT construction is not a kernel theorem.
The finite interface below checks real chronological ownership, including
a 2-by-2 actual greedy witness. It does not establish a bounded full
reciprocal sum or a high-block exact-primorial counterexample.
-/
namespace Erdos460.Acquisition.RectangularReuse

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def Blocker (n : Nat) (S : Nat → Prop) (b q d : Nat) : Prop :=
  b < d ∧ S b ∧ Prime q ∧ q ∣ n-b ∧ q ∣ n-d

theorem greedy_one {n : Nat} {S : Nat → Prop} (h : Greedy n S)
    (hn : 1 < n) : S 1 := by
  apply (h 1).mpr
  refine ⟨hn,?_⟩
  intro a ha _
  have he : a = 0 := by omega
  subst a
  apply (coprime_iff_no_common_prime (by omega : 0 < n-1)).mpr
  intro q hq hq1 hq0
  have hd := Nat.dvd_sub hq0 hq1
  rw [show n-(n-1)=1 by omega,Nat.dvd_one] at hd
  have := hq.1
  omega

theorem blocker_rejects {n d b q : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hb : Blocker n S b q d) : ¬ S d := by
  intro hd
  exact Nat.not_coprime_of_dvd_of_dvd hb.2.2.1.1 hb.2.2.2.2
    hb.2.2.2.1 (((h d).mp hd).2 b hb.1 hb.2.1)

/-- Only the anchor and the guaranteed selected offset 1 are needed
to force every hit in a prescribed target window to be rejected. -/
theorem delay_by_anchor_one {n H p : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hn : 1 < n) (hH : H < n) (hp : Prime p)
    (cover : ∀ d, d ≤ H → p ∣ n-d →
      (0 < d ∧ ¬ Nat.Coprime (n-d) n) ∨
      (1 < d ∧ ¬ Nat.Coprime (n-d) (n-1))) :
    H < owner n S p := by
  by_cases hlate : H < owner n S p
  · exact hlate
  · have hd : owner n S p < n := by omega
    obtain ⟨hs,hdiv⟩ := (owner_spec h hp hd).mp rfl
    rcases cover _ (by omega) hdiv with ⟨hpos,hbad⟩ | ⟨hpos,hbad⟩
    · exact False.elim (hbad (by
        have hc := ((h _).mp hs).2 0 hpos (greedy_zero h (by omega))
        simpa using hc))
    · exact False.elim (hbad (((h _).mp hs).2 1 hpos (greedy_one h hn)))

/-- A blocker at an actual earlier row cannot exceed the positive gap. -/
theorem blocker_gap {n d b q : Nat} {S : Nat → Prop}
    (hd : d < n) (hb : Blocker n S b q d) : q ≤ d-b := by
  have hh := Nat.dvd_sub hb.2.2.2.1 hb.2.2.2.2
  rw [show n-b-(n-d)=d-b by have := hb.1; omega] at hh
  exact Nat.le_of_dvd (by have := hb.1; omega) hh

/-- A late-acquired prime cannot already be an actual blocker in the
window, even if it divides more than one target mark. -/
theorem late_not_blocker {n H d b q : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hd : d ≤ H) (hH : H < n)
    (hl : H < owner n S q) : ¬ Blocker n S b q d := by
  intro hb
  have he := (owner_spec h (d := b) hb.2.2.1 (by have := hb.1; omega)).mpr
    ⟨hb.2.1,hb.2.2.2.1⟩
  have := hb.1
  omega

/-- Exact exclusion interface for a unique real blocker. Every other
small prime factor must be late; factors larger than H cannot block. -/
theorem unique_one_blocker {n H d q : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hn : 1 < n) (hH : H < n) (hd : d ≤ H)
    (h1 : 1 < d) (hq : Prime q) (hqo : q ∣ n-1) (hqd : q ∣ n-d)
    (exclusion : ∀ r, Prime r → r ∣ n-d → r ≤ H →
      r = q ∨ H < owner n S r) :
    Blocker n S 1 q d ∧
      ∀ b r, Blocker n S b r d → b = 1 ∧ r = q := by
  have hS1 := greedy_one h hn
  refine ⟨⟨h1,hS1,hq,hqo,hqd⟩,?_⟩
  intro b r hr
  have hle : r ≤ H := by
    have hg := blocker_gap (by omega : d < n) hr
    omega
  rcases exclusion r hr.2.2.1 hr.2.2.2.2 hle with he | hl
  · subst r
    exact ⟨unique_owner h hq hr.2.1 hS1 hr.2.2.2.1 hqo,rfl⟩
  · exact False.elim (late_not_blocker h hd hH hl hr)

/-- All target hits are simultaneously delayed; each displayed row has
the same uniquely prescribed blocker column, in the actual greedy scan.
The CRT realization and height estimates are separate obligations. -/
theorem rectangle_realization {n H K L : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hn : 1 < n) (hH : H < n)
    (p : Fin K → Nat) (q : Fin L → Nat) (d : Fin K → Fin L → Nat)
    (hp : ∀ i, Prime (p i))
    (cover : ∀ i x, x ≤ H → p i ∣ n-x →
      (0 < x ∧ ¬ Nat.Coprime (n-x) n) ∨
      (1 < x ∧ ¬ Nat.Coprime (n-x) (n-1)))
    (row : ∀ i j, 1 < d i j ∧ d i j ≤ H ∧
      Nat.Coprime (n-d i j) n ∧ p i ∣ n-d i j)
    (hq : ∀ j, Prime (q j) ∧ q j ∣ n-1)
    (hit : ∀ i j, q j ∣ n-d i j)
    (exclusion : ∀ i j r, Prime r → r ∣ n-d i j → r ≤ H →
      r = q j ∨ ∃ k, r = p k) :
    (∀ i, H < owner n S (p i)) ∧
      ∀ i j, ¬ S (d i j) ∧
        Blocker n S 1 (q j) (d i j) ∧
        ∀ b r, Blocker n S b r (d i j) → b = 1 ∧ r = q j := by
  have hlate : ∀ i, H < owner n S (p i) :=
    fun i => delay_by_anchor_one h hn hH (hp i) (cover i)
  refine ⟨hlate,?_⟩
  intro i j
  obtain ⟨h1,hd,_,_⟩ := row i j
  have hx : ∀ r, Prime r → r ∣ n-d i j → r ≤ H →
      r = q j ∨ H < owner n S r := by
    intro r hr hdiv hle
    rcases exclusion i j r hr hdiv hle with he | ⟨k,he⟩
    · exact Or.inl he
    · subst r
      exact Or.inr (hlate k)
  have hb := unique_one_blocker h hn hH hd h1 (hq j).1 (hq j).2 (hit i j) hx
  exact ⟨blocker_rejects h hb.1,hb⟩

/-- A rectangular reuse pattern with two different targets refutes any
injective choice of blocker labels, even when all rows are distinct.
The conclusion applies to every choice, not only a chosen witness. -/
theorem no_injective_choice {n K L : Nat} {S : Nat → Prop}
    (d : Fin K → Fin L → Nat) (q : Fin L → Nat)
    (uniq : ∀ i j b r, Blocker n S b r (d i j) → r = q j)
    (f : Fin K → Fin L → Nat)
    (chosen : ∀ i j, ∃ b, Blocker n S b (f i j) (d i j))
    (i i' : Fin K) (j : Fin L) (_hne : i ≠ i') :
    f i j = f i' j := by
  obtain ⟨b,hb⟩ := chosen i j
  obtain ⟨b',hb'⟩ := chosen i' j
  exact (uniq i j b _ hb).trans (uniq i' j b' _ hb').symm

/-! Executable prefix certificate; verification checks both acceptance
and rejection at every offset, not merely pairwise coprimality. -/

def priorOK (n d : Nat) (xs : List Nat) : Bool :=
  xs.all fun b => decide (b < d → Nat.Coprime (n-d) (n-b))

def prefixCheck (n H : Nat) (xs : List Nat) : Bool :=
  (List.range (H+1)).all fun d => decide (d ∈ xs) == priorOK n d xs

theorem priorOK_iff (n d : Nat) (xs : List Nat) :
    priorOK n d xs = true ↔ ∀ b ∈ xs, b < d → Nat.Coprime (n-d) (n-b) := by
  unfold priorOK
  rw [List.all_eq_true]
  simp only [decide_eq_true_eq]

theorem checked_prefix {n H : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hH : H < n) (xs : List Nat)
    (hc : prefixCheck n H xs = true) :
    ∀ d, d ≤ H → (S d ↔ d ∈ xs) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    have hrow := List.all_eq_true.mp (show (List.range (H+1)).all
      (fun x => decide (x ∈ xs) == priorOK n x xs) = true from hc)
      d (List.mem_range.mpr (by omega : d < H+1))
    have he : decide (d ∈ xs) = priorOK n d xs := by simpa using hrow
    have hlocal : d ∈ xs ↔ ∀ b ∈ xs, b < d → Nat.Coprime (n-d) (n-b) := by
      rw [← priorOK_iff, ← he, decide_eq_true_eq]
    rw [h d, hlocal]
    constructor
    · rintro ⟨_,hprev⟩ b hb hbd
      exact hprev b hbd ((ih b hbd (by omega)).mpr hb)
    · intro hprev
      exact ⟨by omega,fun b hbd hb => hprev b ((ih b hbd (by omega)).mp hb) hbd⟩

theorem prime_of_check (p : Nat) (hp : 1 < p)
    (hc : (List.range (p+1)).all
      (fun d => decide (d ∣ p → d = 1 ∨ d = p)) = true) : Prime p := by
  refine ⟨hp,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by omega : 0 < p) hd
  exact (of_decide_eq_true (List.all_eq_true.mp hc d
    (List.mem_range.mpr (by omega : d < p+1)))) hd

theorem checked_late {n H p : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hH : H < n) (hp : Prime p) (xs : List Nat)
    (hc : prefixCheck n H xs = true)
    (hno : xs.all (fun b => decide (¬ p ∣ n-b)) = true) :
    H < owner n S p := by
  by_cases hl : H < owner n S p
  · exact hl
  · have hd : owner n S p < n := by omega
    obtain ⟨hs,hdiv⟩ := (owner_spec h hp hd).mp rfl
    have hmem := (checked_prefix h hH xs hc _ (by omega)).mp hs
    exact False.elim ((of_decide_eq_true (List.all_eq_true.mp hno _ hmem)) hdiv)

/-- Exact row audit: the only noncoprime earlier row is 1, with
gcd equal to a prime q. -/
theorem checked_unique_row {n H d q : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hH : H < n) (hd : d ≤ H) (h1 : 1 < d)
    (hq : Prime q) (xs : List Nat) (hc : prefixCheck n H xs = true)
    (hg : Nat.gcd (n-d) (n-1) = q)
    (hothers : xs.all (fun b => decide (b < d → b ≠ 1 →
      Nat.Coprime (n-d) (n-b))) = true) :
    Blocker n S 1 q d ∧
      ∀ b r, Blocker n S b r d → b = 1 ∧ r = q := by
  have hS1 := greedy_one h (by omega : 1 < n)
  have hqd := Nat.gcd_dvd_left (n-d) (n-1)
  have hqo := Nat.gcd_dvd_right (n-d) (n-1)
  rw [hg] at hqd hqo
  refine ⟨⟨h1,hS1,hq,hqo,hqd⟩,?_⟩
  intro b r hr
  have hb : b ≤ H := by have := hr.1; omega
  have hmem := (checked_prefix h hH xs hc b hb).mp hr.2.1
  have he : b = 1 := by
    by_cases he : b = 1
    · exact he
    · have hcop := (of_decide_eq_true (List.all_eq_true.mp hothers b hmem)) hr.1 he
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hr.2.2.1.1
        hr.2.2.2.2 hr.2.2.2.1 hcop)
  subst b
  have hdiv := Nat.dvd_gcd hr.2.2.2.2 hr.2.2.2.1
  rw [hg] at hdiv
  rcases hq.2 r hdiv with he | he
  · have := hr.2.2.1.1
    omega
  · exact ⟨rfl,he⟩

def witnessN : Nat := 9307236
def witnessH : Nat := 239
def witnessPrefix : List Nat :=
  [0,1,5,7,13,17,19,23,25,35,37,47,49,53,55,65,67,73,77,79,
   83,89,95,97,109,115,119,139,145,149,157,163,167,173,175,
   187,193,203,205,209,215,223,227,233]

theorem witness_prefix_checked : prefixCheck witnessN witnessH witnessPrefix = true := by
  decide

private theorem prime5 : Prime 5 := prime_of_check 5 (by decide) (by decide)
private theorem prime7 : Prime 7 := prime_of_check 7 (by decide) (by decide)
private theorem prime83 : Prime 83 := prime_of_check 83 (by decide) (by decide)
private theorem prime89 : Prime 89 := prime_of_check 89 (by decide) (by decide)

theorem witness_late (S : Nat → Prop) (h : Greedy witnessN S) :
    witnessH < owner witnessN S 83 ∧ witnessH < owner witnessN S 89 :=
  ⟨checked_late h (by decide) prime83 witnessPrefix witness_prefix_checked (by decide),
   checked_late h (by decide) prime89 witnessPrefix witness_prefix_checked (by decide)⟩

def UniqueOne (n : Nat) (S : Nat → Prop) (d q : Nat) : Prop :=
  Blocker n S 1 q d ∧ ∀ b r, Blocker n S b r d → b=1 ∧ r=q

theorem witness_rectangle (S : Nat → Prop) (h : Greedy witnessN S) :
    UniqueOne witnessN S 31 5 ∧ UniqueOne witnessN S 197 7 ∧
      UniqueOne witnessN S 61 5 ∧ UniqueOne witnessN S 239 7 := by
  exact ⟨checked_unique_row h (H := witnessH) (by decide) (by decide) (by decide)
      prime5 witnessPrefix witness_prefix_checked (by decide) (by decide),
    checked_unique_row h (H := witnessH) (by decide) (by decide) (by decide)
      prime7 witnessPrefix witness_prefix_checked (by decide) (by decide),
    checked_unique_row h (H := witnessH) (by decide) (by decide) (by decide)
      prime5 witnessPrefix witness_prefix_checked (by decide) (by decide),
    checked_unique_row h (H := witnessH) (by decide) (by decide) (by decide)
      prime7 witnessPrefix witness_prefix_checked (by decide) (by decide)⟩

theorem witness_arithmetic :
    witnessH*witnessH < witnessN ∧
    83 ∣ witnessN-31 ∧ 83 ∣ witnessN-197 ∧
    89 ∣ witnessN-61 ∧ 89 ∣ witnessN-239 ∧
    Nat.Coprime (witnessN-31) witnessN ∧ Nat.Coprime (witnessN-197) witnessN ∧
    Nat.Coprime (witnessN-61) witnessN ∧ Nat.Coprime (witnessN-239) witnessN := by
  decide

/-- A concrete actual counterexample to cross-target unit charging,
with two distinct blockers per target, four distinct eligible rows,
and both target labels still unacquired at their common deadline. -/
theorem witness_all :
    (witnessH < owner witnessN (selected witnessN) 83 ∧
     witnessH < owner witnessN (selected witnessN) 89) ∧
    (UniqueOne witnessN (selected witnessN) 31 5 ∧
     UniqueOne witnessN (selected witnessN) 197 7 ∧
     UniqueOne witnessN (selected witnessN) 61 5 ∧
     UniqueOne witnessN (selected witnessN) 239 7) :=
  ⟨witness_late _ (selected_greedy _), witness_rectangle _ (selected_greedy _)⟩

end Erdos460.Acquisition.RectangularReuse

#print axioms Erdos460.Acquisition.RectangularReuse.greedy_one
#print axioms Erdos460.Acquisition.RectangularReuse.blocker_rejects
#print axioms Erdos460.Acquisition.RectangularReuse.delay_by_anchor_one
#print axioms Erdos460.Acquisition.RectangularReuse.blocker_gap
#print axioms Erdos460.Acquisition.RectangularReuse.late_not_blocker
#print axioms Erdos460.Acquisition.RectangularReuse.unique_one_blocker
#print axioms Erdos460.Acquisition.RectangularReuse.rectangle_realization
#print axioms Erdos460.Acquisition.RectangularReuse.no_injective_choice
#print axioms Erdos460.Acquisition.RectangularReuse.priorOK_iff
#print axioms Erdos460.Acquisition.RectangularReuse.checked_prefix
#print axioms Erdos460.Acquisition.RectangularReuse.prime_of_check
#print axioms Erdos460.Acquisition.RectangularReuse.checked_late
#print axioms Erdos460.Acquisition.RectangularReuse.checked_unique_row
#print axioms Erdos460.Acquisition.RectangularReuse.witness_prefix_checked
#print axioms Erdos460.Acquisition.RectangularReuse.witness_late
#print axioms Erdos460.Acquisition.RectangularReuse.witness_rectangle
#print axioms Erdos460.Acquisition.RectangularReuse.witness_arithmetic
#print axioms Erdos460.Acquisition.RectangularReuse.witness_all
