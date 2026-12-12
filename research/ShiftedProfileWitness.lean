import AcquisitionFixedPoint

namespace Erdos460.ShiftedProfileWitness
open Erdos460.Acquisition

def hit (n p j : Nat) : Nat := n%p+j*p
def cofactor (n p j : Nat) : Nat := n/p-j

/-- An executable chronological scan, with the zero anchor handled by the
same rule as every other offset. The list is stored in reverse order. -/
def scan (n : Nat) : Nat → List Nat
  | 0 => []
  | d+1 =>
      let s := scan n d
      if d<n ∧ ∀ a∈s, Nat.Coprime (n-d) (n-a) then d::s else s

/-- The finite checker has exactly the actual greedy meaning on its prefix. -/
theorem scan_spec (n t : Nat) :
    ∀ d, d∈scan n t ↔ d<t ∧ selected n d := by
  induction t with
  | zero =>
      intro d
      simp [scan]
  | succ t ih =>
      have hselect :
          (t<n ∧ ∀ a∈scan n t, Nat.Coprime (n-t) (n-a)) ↔ selected n t := by
        constructor
        · rintro ⟨ht,h⟩
          apply (selected_greedy n t).mpr
          exact ⟨ht,fun a ha hsa => h a ((ih a).mpr ⟨ha,hsa⟩)⟩
        · intro hs
          obtain ⟨ht,h⟩ := (selected_greedy n t).mp hs
          refine ⟨ht,?_⟩
          intro a ha
          obtain ⟨hat,hsa⟩ := (ih a).mp ha
          exact h a hat hsa
      intro d
      by_cases ht : t<n ∧ ∀ a∈scan n t, Nat.Coprime (n-t) (n-a)
      · have hs := hselect.mp ht
        simp only [scan,ite_eq_left ht,List.mem_cons]
        constructor
        · rintro (he|hm)
          · subst d
            exact ⟨by omega,hs⟩
          · obtain ⟨hd,hsd⟩ := (ih d).mp hm
            exact ⟨by omega,hsd⟩
        · rintro ⟨hd,hsd⟩
          by_cases he : d=t
          · exact Or.inl he
          · exact Or.inr ((ih d).mpr ⟨by omega,hsd⟩)
      · have hns : ¬ selected n t := fun hs => ht (hselect.mpr hs)
        simp only [scan,ite_eq_right ht]
        rw [ih d]
        constructor
        · rintro ⟨hd,hsd⟩
          exact ⟨by omega,hsd⟩
        · rintro ⟨hd,hsd⟩
          have hne : d≠t := by
            intro he
            subst d
            exact hns hsd
          exact ⟨by omega,hsd⟩

def checkedPrefix : List Nat :=
  [84,80,74,72,68,62,60,54,48,44,42,38,32,30,24,20,18,14,2,1,0]

/-- A certificate checks each chronological row against an explicit finite
list. It avoids recomputing the recursive scan during kernel reduction. -/
def PrefixTable (n D : Nat) (xs : List Nat) : Prop :=
  ∀ d∈List.range D,
    d∈xs ↔ d<n ∧ ∀ a∈xs, a<d → Nat.Coprime (n-d) (n-a)

theorem prefix_table_spec {n D : Nat} (xs : List Nat) (h : PrefixTable n D xs) :
    ∀ d, d<D → (d∈xs ↔ selected n d) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro hd
      have hrow := h d (List.mem_range.mpr hd)
      constructor
      · intro hm
        obtain ⟨hdn,hprev⟩ := hrow.mp hm
        apply (selected_greedy n d).mpr
        refine ⟨hdn,?_⟩
        intro a had hsa
        exact hprev a ((ih a had (by omega)).mpr hsa) had
      · intro hs
        obtain ⟨hdn,hprev⟩ := (selected_greedy n d).mp hs
        apply hrow.mpr
        refine ⟨hdn,?_⟩
        intro a ham had
        exact hprev a had ((ih a had (by omega)).mp ham)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem checked_prefix_table : PrefixTable 2311 85 checkedPrefix := by
  unfold PrefixTable
  decide

theorem checked_prefix_bound : ∀ d∈checkedPrefix, d<85 := by decide

theorem scan_2311_85 : ∀ d, d∈scan 2311 85 ↔ d∈checkedPrefix := by
  intro d
  rw [scan_spec]
  constructor
  · rintro ⟨hd,hs⟩
    exact (prefix_table_spec checkedPrefix checked_prefix_table d hd).mpr hs
  · intro hd
    have hb := checked_prefix_bound d hd
    exact ⟨hb,(prefix_table_spec checkedPrefix checked_prefix_table d hb).mp hd⟩

theorem selected_of_checked_prefix {d : Nat} (hd : d∈checkedPrefix) :
    selected 2311 d := by
  have hm : d∈scan 2311 85 := (scan_2311_85 d).mpr hd
  exact ((scan_spec 2311 85 d).mp hm).2

def labels : List Nat := [2,3,5,7,11]

/-- A bounded divisibility table is sufficient for the core primality predicate. -/
theorem prime_of_table (p : Nat) (hp : 1<p)
    (hc : ∀ d∈List.range (p+1), d∣p → d=1 ∨ d=p) : Prime p := by
  refine ⟨hp,?_⟩
  intro d hd
  have hle : d≤p := Nat.le_of_dvd (by omega) hd
  exact hc d (List.mem_range.mpr (by omega)) hd

theorem fixture_primes : ∀ q∈13::17::labels, Prime q := by
  have ht : ∀ q∈13::17::labels,
      1<q ∧ ∀ d∈List.range (q+1), d∣q → d=1 ∨ d=q := by decide
  intro q hq
  exact prime_of_table q (ht q hq).1 (ht q hq).2

/-- The checked offsets transfer to every actual ledger, with no assumed
owner values and no alternate greedy convention. -/
theorem actual_owners {tau : Nat → Nat} (h : Ledger 2311 tau) :
    Fresh 2311 tau 1 ∧ tau 13=62 ∧ tau 17=84 ∧
      (∀ q∈labels, tau q=1) := by
  have hs := ledger_to_schedule h
  have he : selected 2311 = Fresh 2311 tau :=
    greedy_unique (selected_greedy 2311) (schedule_to_greedy hs)
  have h1 : Fresh 2311 tau 1 := by
    rw [← he]
    exact selected_of_checked_prefix (by decide)
  have h62 : Fresh 2311 tau 62 := by
    rw [← he]
    exact selected_of_checked_prefix (by decide)
  have h84 : Fresh 2311 tau 84 := by
    rw [← he]
    exact selected_of_checked_prefix (by decide)
  have h13 := fixture_primes 13 (by simp)
  have h17 := fixture_primes 17 (by simp)
  refine ⟨h1,(hs.owns 13 h13 62 (by decide)).mpr ⟨h62,by decide⟩,
    (hs.owns 17 h17 84 (by decide)).mpr ⟨h84,by decide⟩,?_⟩
  intro q hq
  have hp := fixture_primes q
    (List.mem_cons_of_mem 13 (List.mem_cons_of_mem 17 hq))
  have hd : ∀ q∈labels, q∣2311-1 := by decide
  exact (hs.owns q hp 1 (by decide)).mpr ⟨h1,hd q hq⟩

def profiles : List (Nat × Nat × Nat) :=
  [(2,1,1),(3,0,0),(5,2,0),(7,2,2),(11,1,3)]

def RowNumerics (v : Nat × Nat × Nat) : Prop :=
  v.2.1<4 ∧ v.2.2<4 ∧ v.2.1<2311/13 ∧ v.2.2<2311/17 ∧
    hit 2311 13 v.2.1<2311 ∧ hit 2311 17 v.2.2<2311 ∧
    v.1∣cofactor 2311 13 v.2.1 ∧ v.1∣cofactor 2311 17 v.2.2

theorem row_support : ∀ v∈profiles, v.1∈labels ∧ RowNumerics v := by
  unfold RowNumerics
  decide

theorem row_chronology : ∀ v∈profiles,
    1<hit 2311 13 v.2.1 ∧ hit 2311 13 v.2.1<62 ∧
      1<hit 2311 17 v.2.2 ∧ hit 2311 17 v.2.2<84 := by decide

/-- These are actual earlier-owned blockers, and every displayed row
also precedes acquisition of its target prime. -/
def ActualSharedRow (tau : Nat → Nat) (v : Nat × Nat × Nat) : Prop :=
  Prime v.1 ∧ tau v.1=1 ∧ RowNumerics v ∧
    tau v.1<hit 2311 13 v.2.1 ∧ hit 2311 13 v.2.1<tau 13 ∧
      tau v.1<hit 2311 17 v.2.2 ∧ hit 2311 17 v.2.2<tau 17

theorem actual_shared_rows {tau : Nat → Nat} (h : Ledger 2311 tau) :
    ∀ v∈profiles, ActualSharedRow tau v := by
  obtain ⟨_,h13,h17,ho⟩ := actual_owners h
  intro v hv
  obtain ⟨hq,hn⟩ := row_support v hv
  have hp := fixture_primes v.1
    (List.mem_cons_of_mem 13 (List.mem_cons_of_mem 17 hq))
  have howner := ho v.1 hq
  refine ⟨hp,howner,hn,?_⟩
  rw [howner,h13,h17]
  exact row_chronology v hv

def WitnessConclusion (tau : Nat → Nat) : Prop :=
  Prime 13 ∧ Prime 17 ∧ Fresh 2311 tau 1 ∧ tau 13=62 ∧ tau 17=84 ∧
    labels.Nodup ∧ profiles.map (fun v => v.1)=labels ∧
    labels.prod=2310 ∧ 4*13*17+(17-13)<labels.prod ∧
    9<13 ∧ 17≤2*9 ∧ 4*4*9*9≤labels.prod ∧
    (∀ v∈profiles, ActualSharedRow tau v)

/-- The single-envelope assertion fails at this genuine strict anchored
history; the two targets have unequal slot profiles. -/
theorem actual_counterexample {tau : Nat → Nat} (h : Ledger 2311 tau) :
    WitnessConclusion tau := by
  obtain ⟨h1,h13,h17,_⟩ := actual_owners h
  exact ⟨fixture_primes 13 (by simp),fixture_primes 17 (by simp),h1,h13,h17,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    actual_shared_rows h⟩

theorem actual_counterexample_exists :
    ∃ tau, Ledger 2311 tau ∧ WitnessConclusion tau := by
  obtain ⟨tau,h,_⟩ := ledger_exists_unique 2311
  exact ⟨tau,h,actual_counterexample h⟩

/-- Only the anchor precedes offset one. -/
theorem one_fresh {n : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (hn : 1<n) (hc : Nat.Coprime (n-1) n) : Fresh n tau 1 := by
  have hg := schedule_to_greedy (ledger_to_schedule h)
  apply (hg 1).mpr
  refine ⟨hn,?_⟩
  intro a ha _
  have he : a=0 := by omega
  subst a
  simpa only [Nat.sub_zero] using hc

theorem late_after_one {n p : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (hn : 1<n) (hp : Prime p) (h0 : ¬ p∣n) (h1 : ¬ p∣n-1) :
    1<tau p := by
  by_cases ht : 1<tau p
  · exact ht
  · have hi := h.incidence p hp (by omega : tau p<n)
    have he : tau p=0 ∨ tau p=1 := by omega
    rcases he with he|he
    · exact False.elim (h0 (by simpa only [he,Nat.sub_zero] using hi))
    · exact False.elim (h1 (by simpa only [he] using hi))

def bigN : Nat := 6469693231
def bigLabels : List Nat := [2,3,5,7,11,13,17,19,23,29]
def bigProfiles : List (Nat × Nat × Nat) :=
  [(2,1,1),(3,2,1),(5,1,3),(7,3,3),(11,4,1),
    (13,4,8),(17,12,13),(19,0,10),(23,12,16),(29,5,0)]

theorem big_primes : ∀ q∈31::37::bigLabels, Prime q := by
  have ht : ∀ q∈31::37::bigLabels,
      1<q ∧ ∀ d∈List.range (q+1), d∣q → d=1 ∨ d=q := by decide
  intro q hq
  exact prime_of_table q (ht q hq).1 (ht q hq).2

theorem big_owners {tau : Nat → Nat} (h : Ledger bigN tau) :
    Fresh bigN tau 1 ∧ 1<tau 31 ∧ 1<tau 37 ∧
      (∀ q∈bigLabels, tau q=1) := by
  have h1 := one_fresh h (by decide) (by decide)
  have hp := big_primes 31 (by simp)
  have hr := big_primes 37 (by simp)
  refine ⟨h1,late_after_one h (by decide) hp (by decide) (by decide),
    late_after_one h (by decide) hr (by decide) (by decide),?_⟩
  intro q hq
  have hprime := big_primes q
    (List.mem_cons_of_mem 31 (List.mem_cons_of_mem 37 hq))
  have hd : ∀ q∈bigLabels, q∣bigN-1 := by decide
  exact ((ledger_to_schedule h).owns q hprime 1 (by decide)).mpr ⟨h1,hd q hq⟩

def BigRowNumerics (v : Nat × Nat × Nat) : Prop :=
  v.2.1<30 ∧ v.2.2<30 ∧ v.2.1<bigN/31 ∧ v.2.2<bigN/37 ∧
    1<hit bigN 31 v.2.1 ∧ hit bigN 31 v.2.1<bigN ∧
    1<hit bigN 37 v.2.2 ∧ hit bigN 37 v.2.2<bigN ∧
    v.1∣cofactor bigN 31 v.2.1 ∧ v.1∣cofactor bigN 37 v.2.2

theorem big_row_table : ∀ v∈bigProfiles, v.1∈bigLabels ∧ BigRowNumerics v := by
  unfold BigRowNumerics
  decide

def BigWitnessConclusion (tau : Nat → Nat) : Prop :=
  Prime 31 ∧ Prime 37 ∧ Fresh bigN tau 1 ∧ 1<tau 31 ∧ 1<tau 37 ∧
    bigLabels.Nodup ∧ bigProfiles.map (fun v => v.1)=bigLabels ∧
    bigLabels.prod=6469693230 ∧ (30*31*37)^2≤bigLabels.prod ∧
    (4*30*19*19)^2≤bigLabels.prod ∧
    (∀ v∈bigProfiles, Prime v.1 ∧ tau v.1=1 ∧ BigRowNumerics v)

/-- This positive control has enough label product for the two-class
threshold. It certifies that owner one precedes every row, and that both
targets are unacquired at one. No later target-acquisition time is asserted. -/
theorem big_actual_profile {tau : Nat → Nat} (h : Ledger bigN tau) :
    BigWitnessConclusion tau := by
  obtain ⟨h1,hp,hr,ho⟩ := big_owners h
  refine ⟨big_primes 31 (by simp),big_primes 37 (by simp),h1,hp,hr,
    by decide,by decide,by decide,by decide,by decide,?_⟩
  intro v hv
  obtain ⟨hq,hn⟩ := big_row_table v hv
  exact ⟨big_primes v.1
    (List.mem_cons_of_mem 31 (List.mem_cons_of_mem 37 hq)),ho v.1 hq,hn⟩

theorem big_actual_profile_exists :
    ∃ tau, Ledger bigN tau ∧ BigWitnessConclusion tau := by
  obtain ⟨tau,h,_⟩ := ledger_exists_unique bigN
  exact ⟨tau,h,big_actual_profile h⟩

def ParallelAfterDeletion (q : Nat) : Prop :=
  ∀ v∈bigProfiles, v.1≠q → ∀ w∈bigProfiles, w.1≠q →
    v.2.1+w.2.2=w.2.1+v.2.2

/-- Every single-label deletion leaves the two profiles different even
after allowing a common additive shift of all retained slots. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem every_single_deletion_separates :
    ∀ q∈bigLabels, ¬ ParallelAfterDeletion q := by
  unfold ParallelAfterDeletion
  decide

#print axioms scan_spec
#print axioms prefix_table_spec
#print axioms checked_prefix_table
#print axioms scan_2311_85
#print axioms fixture_primes
#print axioms actual_owners
#print axioms row_support
#print axioms row_chronology
#print axioms actual_shared_rows
#print axioms actual_counterexample
#print axioms actual_counterexample_exists
#print axioms one_fresh
#print axioms late_after_one
#print axioms big_primes
#print axioms big_owners
#print axioms big_row_table
#print axioms big_actual_profile
#print axioms big_actual_profile_exists
#print axioms every_single_deletion_separates

end Erdos460.ShiftedProfileWitness
