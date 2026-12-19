module
public import Lean

@[expose] public section
namespace Erdos460.EndpointPacket

def wheel : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * wheel k

def survives (n d : Nat) : Prop :=
  0 < d ∧ d < n ∧ ∀ q, 2 ≤ q → q ≤ d → ¬ q ∣ n-d

theorem wheel_coprime_iff (m D : Nat) :
    Nat.Coprime m (wheel D) ↔ ∀ q, 2 ≤ q → q ≤ D → ¬ q ∣ m := by
  induction D with
  | zero =>
    constructor
    · intro _ q hq hD
      omega
    · intro _
      exact Nat.coprime_one_right _
  | succ D ih =>
    simp only [wheel, Nat.coprime_mul_iff_right, ih]
    constructor
    · rintro ⟨hc, h⟩ q hq hD hdiv
      by_cases h' : q ≤ D
      · exact h q hq h' hdiv
      · have hEq : q = D+1 := by omega
        subst q
        have hOne := Nat.dvd_gcd hdiv (Nat.dvd_refl (D+1))
        rw [hc.gcd_eq_one] at hOne
        have htwo := Nat.dvd_one.mp hOne
        omega
    · intro h
      refine ⟨?_, fun q hq hD => h q hq (by omega)⟩
      show m.gcd (D+1) = 1
      have hPos := Nat.gcd_pos_of_pos_right m (show 0 < D+1 by omega)
      have hLe := Nat.gcd_le_right m (show 0 < D+1 by omega)
      by_cases hOne : m.gcd (D+1) = 1
      · exact hOne
      · exact False.elim (h _ (by omega) hLe (Nat.gcd_dvd_left _ _))

def residueProd (n W : Nat) : List Nat → Nat
  | [] => 1 % W
  | d :: ds => ((n-d) * residueProd n W ds) % W

theorem residueProd_eq (n W : Nat) (ds : List Nat) :
    residueProd n W ds = (ds.map (fun d => n-d)).prod % W := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [residueProd, ih, List.map_cons, List.prod_cons, Nat.mul_mod_mod]

theorem residueProd_coprime_iff (n W : Nat) (ds : List Nat) :
    Nat.Coprime (residueProd n W ds) W ↔
      ∀ d ∈ ds, Nat.Coprime (n-d) W := by
  rw [residueProd_eq]
  have step (x : Nat) : Nat.Coprime (x % W) W ↔ Nat.Coprime x W := by
    change Nat.gcd (x % W) W = 1 ↔ Nat.gcd x W = 1
    rw [Nat.gcd_comm x W, Nat.gcd_rec W x]
  rw [step]
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp [List.prod_cons, Nat.coprime_mul_iff_left, ih]

theorem commonCut_sound {n D : Nat} {ds : List Nat}
    (hRows : ∀ d ∈ ds, 0 < d ∧ d < n ∧ d ≤ D)
    (hGcd : (residueProd n (wheel D) ds).gcd (wheel D) = 1) :
    ∀ d ∈ ds, survives n d := by
  intro d hd
  obtain ⟨dPos, dn, dD⟩ := hRows d hd
  have hc := (residueProd_coprime_iff n (wheel D) ds).mp hGcd d hd
  exact ⟨dPos, dn, fun q hq hqd => (wheel_coprime_iff _ _).mp hc q hq (Nat.le_trans hqd dD)⟩

theorem commonCut_has_failure {n D : Nat} {ds : List Nat}
    (hRows : ∀ d ∈ ds, D ≤ d)
    (hBad : (residueProd n (wheel D) ds).gcd (wheel D) ≠ 1) :
    ∃ d ∈ ds, ¬ survives n d := by
  classical
  by_cases h : ∃ d ∈ ds, ¬ survives n d
  · exact h
  · apply False.elim
    apply hBad
    apply (residueProd_coprime_iff n (wheel D) ds).mpr
    intro d hd
    have hv : survives n d := by
      by_cases hv : survives n d
      · exact hv
      · exact False.elim (h ⟨d,hd,hv⟩)
    exact (wheel_coprime_iff _ _).mpr
      (fun q hq hqD => hv.2.2 q hq (Nat.le_trans hqD (hRows d hd)))

def checkRow (n d : Nat) : Bool :=
  decide (0 < d ∧ d < n ∧ (n-d).gcd (wheel d) = 1)

theorem checkRow_iff (n d : Nat) : checkRow n d = true ↔ survives n d := by
  simp only [checkRow, decide_eq_true_eq, survives]
  exact and_congr_right (fun _ => and_congr_right
    (fun _ => wheel_coprime_iff (n-d) d))

theorem mixed_threshold_control :
    checkRow 10 1 = true ∧ checkRow 10 3 = true ∧
      ((residueProd 10 (wheel 3) [1,3]).gcd (wheel 3) ≠ 1) := by decide

theorem lower_cut_not_all_dirty :
    ((residueProd 10 (wheel 2) [2,3]).gcd (wheel 2) ≠ 1) ∧
    checkRow 10 2 = false ∧ checkRow 10 3 = true := by decide

theorem bad_endpoint_control :
    checkRow 15 3 = false ∧ checkRow 15 15 = false := by decide

def verifiedRows (n : Nat) : List Nat :=
  (List.range n).filter (checkRow n)

def mass (ds : List Nat) : Rat :=
  (ds.map fun d : Nat => Rat.divInt 1 (Int.ofNat d)).sum

private theorem mass_mono {ds es : List Nat} (h : ds.Sublist es) :
    mass ds ≤ mass es := by
  induction h with
  | slnil => exact Rat.le_refl
  | @cons ds es d h ih =>
    show mass ds ≤ Rat.divInt 1 d + mass es
    have hn : 0 ≤ Rat.divInt 1 d := Rat.divInt_nonneg (by decide) (Int.natCast_nonneg _)
    have hs := (Rat.add_le_add_right (c := mass es)).2 hn
    rw [Rat.zero_add] at hs
    exact Rat.le_trans ih hs
  | @cons_cons ds es d h ih =>
    show Rat.divInt 1 d + mass ds ≤ Rat.divInt 1 d + mass es
    exact Rat.add_le_add_left.2 ih

def checkPacket (n : Nat) (rows : List Nat) (threshold : Rat) : Bool :=
  rows.isSublist (List.range n) && rows.all (checkRow n) &&
    decide (threshold < mass rows)

theorem packet_sound {n : Nat} {rows : List Nat} {threshold : Rat}
    (h : checkPacket n rows threshold = true) :
    rows.Nodup ∧ (∀ d ∈ rows, survives n d) ∧ threshold < mass (verifiedRows n) := by
  simp only [checkPacket, Bool.and_eq_true, decide_eq_true_eq,
    List.isSublist_iff_sublist, List.all_eq_true] at h
  obtain ⟨⟨hSub, hRows⟩, hMass⟩ := h
  have hs : rows.Sublist (verifiedRows n) := by
    have hf := hSub.filter (checkRow n)
    rwa [List.filter_eq_self.mpr hRows] at hf
  exact ⟨hSub.nodup List.nodup_range, fun d hd => (checkRow_iff _ _).mp (hRows d hd),
    (Rat.lt_iff_le_and_not_ge).2 ⟨Rat.le_trans ((Rat.lt_iff_le_and_not_ge).1 hMass).1 (mass_mono hs),
      fun hh => ((Rat.lt_iff_le_and_not_ge).1 hMass).2 (Rat.le_trans (mass_mono hs) hh)⟩⟩

theorem packet_controls :
    checkPacket 10 [1,3] (Rat.divInt 5 4) = true ∧
    checkPacket 10 [1,3] (Rat.divInt 4 3) = false ∧
    checkPacket 10 [1,1] (Rat.divInt 5 4) = false ∧
    checkPacket 15 [3] 0 = false := by
  decide +kernel


/-- Leaf evaluation need not construct the full factorial. -/
def wheelResidue (m : Nat) : Nat → Nat
  | 0 => 1 % m
  | k+1 => ((k+1) * wheelResidue m k) % m

theorem wheelResidue_eq (m D : Nat) :
    wheelResidue m D = wheel D % m := by
  induction D with
  | zero => rfl
  | succ k ih => simp only [wheelResidue, ih, wheel, Nat.mul_mod_mod]

theorem wheelResidue_lt (m D : Nat) (hm : 0 < m) :
    wheelResidue m D < m := by
  rw [wheelResidue_eq]
  exact Nat.mod_lt _ hm

def checkRowSmall (n d : Nat) : Bool :=
  decide (0 < d ∧ d < n ∧ (n-d).gcd (wheelResidue (n-d) d) = 1)

theorem checkRowSmall_eq (n d : Nat) : checkRowSmall n d = checkRow n d := by
  have he : (n-d).gcd (wheelResidue (n-d) d) = (n-d).gcd (wheel d) := by
    rw [wheelResidue_eq, Nat.gcd_comm (n-d) (wheel d % (n-d))]
    exact (Nat.gcd_rec (n-d) (wheel d)).symm
  simp [checkRowSmall, checkRow, he]

def checkSmallPacket (n : Nat) (rows : List Nat) (threshold : Rat) : Bool :=
  rows.isSublist (List.range n) && rows.all (checkRowSmall n) &&
    decide (threshold < mass rows)

theorem smallPacket_sound {n : Nat} {rows : List Nat} {threshold : Rat}
    (h : checkSmallPacket n rows threshold = true) :
    rows.Nodup ∧ (∀ d ∈ rows, survives n d) ∧ threshold < mass (verifiedRows n) := by
  apply packet_sound (n := n) (rows := rows) (threshold := threshold)
  have hp : checkRowSmall n = checkRow n := funext (checkRowSmall_eq n)
  simpa only [checkSmallPacket, checkPacket, hp] using h

end Erdos460.EndpointPacket
#print axioms Erdos460.EndpointPacket.packet_sound
#print axioms Erdos460.EndpointPacket.packet_controls
#print axioms Erdos460.EndpointPacket.wheel_coprime_iff
#print axioms Erdos460.EndpointPacket.residueProd_eq
#print axioms Erdos460.EndpointPacket.residueProd_coprime_iff
#print axioms Erdos460.EndpointPacket.commonCut_sound
#print axioms Erdos460.EndpointPacket.commonCut_has_failure
#print axioms Erdos460.EndpointPacket.checkRow_iff
#print axioms Erdos460.EndpointPacket.mixed_threshold_control
#print axioms Erdos460.EndpointPacket.lower_cut_not_all_dirty
#print axioms Erdos460.EndpointPacket.bad_endpoint_control
#print axioms Erdos460.EndpointPacket.wheelResidue_eq
#print axioms Erdos460.EndpointPacket.wheelResidue_lt
#print axioms Erdos460.EndpointPacket.checkRowSmall_eq
#print axioms Erdos460.EndpointPacket.smallPacket_sound
