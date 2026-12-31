import Delay

namespace Erdos460.AdaptiveDeep
open MiddleDelay

/-- Both scans use exactly the positive offsets a<n. -/
def Scan (anchor : Bool) (n : Nat) (B : Nat → Bool) : Prop :=
  (∀ a, B a = true → 0 < a ∧ a < n) ∧
  ∀ a, 0 < a → a < n →
    (B a = true ↔ (anchor = true → Nat.Coprime (n-a) n) ∧
      ∀ b, B b = true → b < a → Nat.Coprime (n-a) (n-b))

def deep (n F a : Nat) : Bool :=
  (List.range (F*a+1)).all (fun d => decide (d < 2 ∨ ¬ d ∣ n-a))

theorem deep_iff (n F a : Nat) :
    deep n F a = true ↔ ∀ p, Prime p → p ∣ n-a → F*a < p := by
  unfold deep
  rw [List.all_eq_true]
  constructor
  · intro h p hp hd
    by_cases hlt : F*a < p
    · exact hlt
    · have hh := h p (List.mem_range.mpr (by omega))
      have hh' : p < 2 ∨ ¬ p ∣ n-a := of_decide_eq_true hh
      rcases hh' with hh' | hh'
      · have := hp.1
        omega
      · exact False.elim (hh' hd)
  · intro h d hd
    apply decide_eq_true
    by_cases hs : d < 2
    · exact Or.inl hs
    · right
      intro hdiv
      obtain ⟨p,hp,hpd⟩ := prime_factor d (by omega)
      have hle := Nat.le_of_dvd (by omega : 0 < d) hpd
      have hh := h p hp (Nat.dvd_trans hpd hdiv)
      have hlt := List.mem_range.mp hd
      omega

theorem deep_forced {anchor : Bool} {n F a : Nat} {B : Nat → Bool}
    (hS : Scan anchor n B) (ha : 0 < a) (han : a < n)
    (hF : 1 ≤ F) (hdeep : deep n F a = true) : B a = true := by
  have hp := (deep_iff n F a).mp hdeep
  have hmul : a ≤ F*a := by
    simpa using Nat.mul_le_mul_right a hF
  apply (hS.2 a ha han).mpr
  constructor
  · intro _
    by_cases h : Nat.Coprime (n-a) n
    · exact h
    · obtain ⟨p,hp',hd,hdn⟩ := common_prime (by omega) h
      have hg : p ∣ a := by
        have he : n-(n-a)=a := by omega
        rw [← he]
        exact Nat.dvd_sub hdn hd
      have hle := Nat.le_of_dvd ha hg
      have hlt := hp p hp' hd
      omega
  · intro b hb hba
    by_cases h : Nat.Coprime (n-a) (n-b)
    · exact h
    · obtain ⟨p,hp',hd,hdb⟩ := common_prime (by omega) h
      have hg : p ∣ a-b := by
        have he : (n-b)-(n-a)=a-b := by omega
        rw [← he]
        exact Nat.dvd_sub hdb hd
      have hle := Nat.le_of_dvd (by omega : 0 < a-b) hg
      have hlt := hp p hp' hd
      omega

def within (n L D a : Nat) : Bool :=
  decide (0<a ∧ a<n ∧ L≤a ∧ a≤D)

def selected (n L D : Nat) (B : Nat → Bool) (a : Nat) : Bool :=
  within n L D a && B a

/-- A list of (start offset, factor multiplier) tests. All active
    tests are required. The strict cutoff is independent of the tests. -/
def profile (n L D : Nat) (bands : List (Nat × Nat)) (a : Nat) : Bool :=
  within n L D a && bands.all (fun t => decide (a<t.1) || deep n t.2 a)

def fringe (n D : Nat) (B : Nat → Bool) (t : Nat × Nat) (a : Nat) : Bool :=
  selected n t.1 D B a && !(deep n t.2 a)

def mass (w : Nat → Nat) (P : Nat → Bool) : List Nat → Nat
  | [] => 0
  | a::as => (if P a then w a else 0) + mass w P as

def bill (w : Nat → Nat) (P : (Nat × Nat) → Nat → Bool) (xs : List Nat) :
    List (Nat × Nat) → Nat
  | [] => 0
  | t::ts => mass w (P t) xs + bill w P xs ts

theorem profile_forced {anchor : Bool} {n L D F : Nat} {B : Nat → Bool}
    {bands : List (Nat × Nat)} (hS : Scan anchor n B)
    (hbase : (L,F) ∈ bands) (hF : 1≤F) {a : Nat}
    (h : profile n L D bands a = true) :
    selected n L D B a = true := by
  have hh := Bool.and_eq_true_iff.mp h
  have hi : 0<a ∧ a<n ∧ L≤a ∧ a≤D := of_decide_eq_true hh.1
  have ht := (List.all_eq_true.mp hh.2) (L,F) hbase
  have hdeep : deep n F a = true := by
    have hn : ¬ a<L := by omega
    simpa [hn] using ht
  exact Bool.and_eq_true_iff.mpr ⟨hh.1,deep_forced hS hi.1 hi.2.1 hF hdeep⟩

theorem gap_has_fringe {n L D : Nat} {B : Nat → Bool}
    {bands : List (Nat × Nat)} {a : Nat}
    (hs : selected n L D B a = true) (hp : profile n L D bands a = false) :
    ∃ t ∈ bands, fringe n D B t a = true := by
  have hh := Bool.and_eq_true_iff.mp hs
  have hi : 0<a ∧ a<n ∧ L≤a ∧ a≤D := of_decide_eq_true hh.1
  have hnot : ¬ ∀ t ∈ bands, (decide (a<t.1) || deep n t.2 a) = true := by
    intro h
    have ht := List.all_eq_true.mpr h
    have he : profile n L D bands a = true := Bool.and_eq_true_iff.mpr ⟨hh.1,ht⟩
    simp [hp] at he
  classical
  by_cases hex : ∃ t ∈ bands, fringe n D B t a = true
  · exact hex
  · exfalso
    apply hnot
    intro t ht
    by_cases hlt : a<t.1
    · simp [hlt]
    · cases hd : deep n t.2 a with
      | true => simp
      | false =>
        exfalso
        apply hex
        refine ⟨t,ht,?_⟩
        have hw : within n t.1 D a = true := decide_eq_true ⟨hi.1,hi.2.1,by omega,hi.2.2.2⟩
        simp [fringe,selected,hw,hh.2,hd]

theorem mass_mono (w : Nat → Nat) (P Q : Nat → Bool) (xs : List Nat)
    (h : ∀ a ∈ xs, P a = true → Q a = true) :
    mass w P xs ≤ mass w Q xs := by
  induction xs with
  | nil => simp [mass]
  | cons a as ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    cases hp : P a with
    | false => cases hq : Q a <;> simp [mass,hp,hq] <;> omega
    | true =>
      have hq := h a (by simp) hp
      simp [mass,hp,hq]
      omega

theorem mass_union_le (w : Nat → Nat) (P Q : Nat → Bool) (xs : List Nat) :
    mass w (fun a => P a || Q a) xs ≤ mass w P xs + mass w Q xs := by
  induction xs with
  | nil => simp [mass]
  | cons a as ih =>
    cases hp : P a <;> cases hq : Q a <;> simp [mass,hp,hq] <;> omega

theorem mass_any_le_bill (w : Nat → Nat) (P : (Nat × Nat) → Nat → Bool)
    (xs : List Nat) (ts : List (Nat × Nat)) :
    mass w (fun a => ts.any (fun t => P t a)) xs ≤ bill w P xs ts := by
  induction ts with
  | nil =>
    induction xs with
    | nil => simp [mass,bill]
    | cons a as ih =>
      change mass w (fun _ => false) as ≤ 0 at ih
      simpa [mass,bill] using ih
  | cons t ts ih =>
    have h := mass_union_le w (P t) (fun a => ts.any (fun t => P t a)) xs
    change mass w (fun a => P t a || ts.any (fun t => P t a)) xs ≤
      mass w (P t) xs + bill w P xs ts
    omega

theorem mass_split (w : Nat → Nat) (P Q : Nat → Bool) (xs : List Nat)
    (h : ∀ a ∈ xs, Q a = true → P a = true) :
    mass w P xs = mass w Q xs + mass w (fun a => P a && !Q a) xs := by
  induction xs with
  | nil => simp [mass]
  | cons a as ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    cases hq : Q a with
    | false => cases hp : P a <;> simp [mass,hp,hq] <;> omega
    | true =>
      have hp := h a (by simp) hq
      simp [mass,hp,hq]
      omega

/-- Exact finite sandwich; an overlapping tail bill is an upper bound,
    not a disjoint partition. No analytic sieve estimate is assumed. -/
theorem profile_sandwich {anchor : Bool} {n L D F : Nat} {B : Nat → Bool}
    (hS : Scan anchor n B) (bands : List (Nat × Nat))
    (hbase : (L,F) ∈ bands) (hF : 1≤F) (w : Nat → Nat) (xs : List Nat) :
    mass w (profile n L D bands) xs ≤ mass w (selected n L D B) xs ∧
    mass w (selected n L D B) xs ≤
      mass w (profile n L D bands) xs + bill w (fringe n D B) xs bands := by
  have hsub (a : Nat) (_ha : a ∈ xs) (h : profile n L D bands a = true) :
      selected n L D B a = true := profile_forced hS hbase hF h
  refine ⟨mass_mono w _ _ xs hsub,?_⟩
  have hs := mass_split w _ _ xs hsub
  have hc : mass w (fun a => selected n L D B a && !(profile n L D bands a)) xs ≤
      mass w (fun a => bands.any (fun t => fringe n D B t a)) xs := by
    apply mass_mono
    intro a _ h
    have hh := Bool.and_eq_true_iff.mp h
    exact List.any_eq_true.mpr (gap_has_fringe hh.1 ((by cases he : profile n L D bands a <;> simp_all)))
  have hb := mass_any_le_bill w (fringe n D B) xs bands
  omega

/-- For both actual scans the arithmetic profile is common. The difference
    of scaled reciprocal sums is bounded by the sum of the two bills
    (or individually by the larger one). -/
theorem same_endpoint {n L D F : Nat} {B C : Nat → Bool}
    (hB : Scan true n B) (hC : Scan false n C)
    (bands : List (Nat × Nat)) (hbase : (L,F) ∈ bands) (hF : 1≤F)
    (w : Nat → Nat) (xs : List Nat) :
    mass w (selected n L D B) xs ≤
      mass w (selected n L D C) xs + bill w (fringe n D B) xs bands ∧
    mass w (selected n L D C) xs ≤
      mass w (selected n L D B) xs + bill w (fringe n D C) xs bands := by
  have h1 := profile_sandwich (D:=D) hB bands hbase hF w xs
  have h2 := profile_sandwich (D:=D) hC bands hbase hF w xs
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem boundary_controls :
    deep 30 3 7 = true ∧ deep 30 4 7 = false ∧
    deep 22 3 1 = false ∧ deep 30 100 29 = true ∧
    profile 30 1 29 [(1,1),(7,4)] 7 = false ∧
    profile 30 1 29 [(1,1),(8,4)] 7 = true ∧
    profile 30 1 30 [(1,1)] 30 = false ∧
    profile 30 0 29 [(0,1)] 0 = false := by decide

#print axioms deep_iff
#print axioms deep_forced
#print axioms profile_forced
#print axioms gap_has_fringe
#print axioms profile_sandwich
#print axioms same_endpoint
#print axioms boundary_controls
end Erdos460.AdaptiveDeep
