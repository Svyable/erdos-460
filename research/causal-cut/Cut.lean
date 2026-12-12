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
namespace CausalCut
def Consumed (n : Nat) (used : List Nat) (g : Nat) : Prop :=
  2 ≤ g ∧ ∃ c ∈ used, g ∣ n-c
def Available (n : Nat) (used : List Nat) (b : Nat) : Prop :=
  ∀ g : Nat, 2 ≤ g → g ∣ n-b → ¬ Consumed n used g
theorem resource_spec (n b : Nat) (used : List Nat) (hb : b < n) :
    Fresh n b used ↔ Available n used b := by
  rw [fresh_iff n b used hb]
  constructor
  · intro h g hg hd hc
    obtain ⟨_, c, hm, he⟩ := hc
    exact h c hm g hg hd he
  · intro h c hc g hg hd he
    exact h g hg hd ⟨hg,c,hc,he⟩
theorem resource_update (n b g : Nat) (used : List Nat) :
    Consumed n (b::used) g ↔ Consumed n used g ∨ (2 ≤ g ∧ g ∣ n-b) := by
  simp only [Consumed, List.mem_cons]
  constructor
  · rintro ⟨hg,c,hc,hd⟩
    rcases hc with rfl | hc
    · exact Or.inr ⟨hg,hd⟩
    · exact Or.inl ⟨hg,c,hc,hd⟩
  · rintro (⟨hg,c,hc,hd⟩ | ⟨hg,hd⟩)
    · exact ⟨hg,c,Or.inr hc,hd⟩
    · exact ⟨hg,b,Or.inl rfl,hd⟩
#print axioms resource_spec
#print axioms resource_update
end CausalCut
namespace CausalCut
def Anchored (n : Nat) : List Nat :=
  scan n [0] (List.range n |>.drop 1)
def Middle (n Y : Nat) : List Nat :=
  (Anchored n).filter (fun a => Y < a && a*a < n)
def weight (xs : List Nat) : Rat :=
  (xs.map (fun (a : Nat) => if a = 0 then 0 else (1 : Rat) / (a : Rat))).sum
def Diverges : Prop :=
  ∀ C : Rat, ∃ N : Nat, ∀ n ≥ N, C < weight (Anchored n)
def PrimorialMiddleDiverges (P : Nat → Nat) : Prop :=
  ∀ C : Rat, ∃ N : Nat, ∀ Y ≥ N, C < weight (Middle (P Y) Y)
def PrimorialMiddleBounded (P : Nat → Nat) : Prop :=
  ∃ C : Rat, ∀ N : Nat, ∃ Y ≥ N, weight (Middle (P Y) Y) ≤ C
end CausalCut
namespace CausalCut
def primeTest (p : Nat) : Bool :=
  2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)
def primorial (Y : Nat) : Nat :=
  ((List.range (Y+1)).filter primeTest).prod
def MiddleTarget : Prop := PrimorialMiddleDiverges primorial
def MiddleCountertarget : Prop := PrimorialMiddleBounded primorial
#eval primorial 7
#eval Anchored 30
#eval weight (Anchored 30)
end CausalCut
namespace CausalCut
theorem scan_append (n : Nat) (used xs ys : List Nat) :
    scan n used (xs ++ ys) = scan n (scan n used xs) ys := by
  induction xs generalizing used with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, scan]
    split
    · exact ih (b::used)
    · exact ih used
theorem consumed_monotone (n : Nat) (used todo : List Nat) (g : Nat)
    (h : Consumed n used g) : Consumed n (scan n used todo) g := by
  obtain ⟨hg,c,hc,hd⟩ := h
  exact ⟨hg,c,scan_preserves n used todo c hc,hd⟩
theorem prefix_resource_monotone (n : Nat) (used xs ys : List Nat) (g : Nat)
    (h : Consumed n (scan n used xs) g) :
    Consumed n (scan n used (xs ++ ys)) g := by
  rw [scan_append]
  exact consumed_monotone n _ ys g h
#print axioms scan_append
#print axioms consumed_monotone
#print axioms prefix_resource_monotone
end CausalCut
namespace CausalCut
theorem scan_resource_cover (n : Nat) (used todo : List Nat)
    (hb : ∀ b ∈ todo, b < n) :
    ∀ b ∈ todo, n-b ≠ 1 →
      ∃ g : Nat, g ∣ n-b ∧ Consumed n (scan n used todo) g := by
  intro b hm hn
  rcases scan_cover n used todo hb b hm with hs | ⟨c,hc,g,hg,hd,he⟩
  · have hpos := hb b hm
    exact ⟨n-b, Nat.dvd_refl _, by
      exact ⟨by omega,b,hs,Nat.dvd_refl _⟩⟩
  · exact ⟨g,hd,hg,c,hc,he⟩
theorem cut_fresh_exclusion (n : Nat) (used xs ys : List Nat) (b : Nat)
    (hb : b < n) (hm : b ∈ xs) (hn : n-b ≠ 1)
    (hx : ∀ a ∈ xs, a < n) :
    ¬ Fresh n b (scan n used (xs ++ ys)) := by
  obtain ⟨g,hd,hc⟩ := scan_resource_cover n used xs hx b hm hn
  intro hf
  exact (resource_spec n b _ hb).mp hf g hc.1 hd
    (prefix_resource_monotone n used xs ys g hc)
#print axioms scan_resource_cover
#print axioms cut_fresh_exclusion
end CausalCut
namespace CausalCut
def Saturates (n : Nat) (todo owners : List Nat) : Prop :=
  ∀ b ∈ todo, n-b ≠ 1 →
    ∃ g : Nat, g ∣ n-b ∧ Consumed n owners g
def Admissible (n : Nat) (todo owners : List Nat) : Prop :=
  Compatible n owners ∧ 0 ∈ owners ∧
  (∀ a ∈ owners, a = 0 ∨ a ∈ todo) ∧ Saturates n todo owners
theorem scan_subset (n : Nat) (used todo : List Nat) :
    ∀ a ∈ scan n used todo, a ∈ used ∨ a ∈ todo := by
  induction todo generalizing used with
  | nil => intro a ha; exact Or.inl ha
  | cons b bs ih =>
    intro a ha
    simp only [scan] at ha
    split at ha
    · rcases ih (b::used) a ha with h | h
      · simp only [List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inr (by simp)
        · exact Or.inl h
      · exact Or.inr (by simp [h])
    · rcases ih used a ha with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
theorem greedy_admissible (n : Nat) (todo : List Nat)
    (hb : ∀ b ∈ todo, b < n) :
    Admissible n todo (scan n [0] todo) := by
  refine ⟨scan_compatible n [0] todo (by simp [Compatible]),
    scan_preserves n [0] todo 0 (by simp), ?_, scan_resource_cover n [0] todo hb⟩
  intro a ha
  simpa using scan_subset n [0] todo a ha
def CostFloor (n : Nat) (todo : List Nat) (C : Rat) : Prop :=
  ∀ owners, Admissible n todo owners → C < weight owners
theorem cost_transfer (n : Nat) (todo : List Nat) (C : Rat)
    (hb : ∀ b ∈ todo, b < n) (h : CostFloor n todo C) :
    C < weight (scan n [0] todo) :=
  h _ (greedy_admissible n todo hb)
#print axioms scan_subset
#print axioms greedy_admissible
#print axioms cost_transfer
end CausalCut
namespace CausalCut
def FullFloorDiverges : Prop :=
  ∀ C : Rat, ∃ N : Nat, ∀ n ≥ N,
    CostFloor n (List.range n |>.drop 1) C
theorem full_floor_reduction (h : FullFloorDiverges) : Diverges := by
  intro C
  obtain ⟨N,hN⟩ := h C
  refine ⟨N,?_⟩
  intro n hn
  apply cost_transfer n _ C
  · intro b hb
    exact List.mem_range.mp (List.mem_of_mem_drop hb)
  · exact hN n hn
#print axioms full_floor_reduction
end CausalCut
namespace CausalCut
/-- A proposed decision trace must accept exactly the fresh candidates. -/
def ValidTrace (n : Nat) : List Nat → List (Nat × Bool) → Prop
  | _, [] => True
  | used, (b,t)::tail =>
    (t = true ↔ Fresh n b used) ∧
    ValidTrace n (if t then b::used else used) tail
def executeTrace (used : List Nat) : List (Nat × Bool) → List Nat
  | [] => used
  | (b,t)::tail => executeTrace (if t then b::used else used) tail
theorem trace_exact (n : Nat) (used : List Nat) (tr : List (Nat × Bool))
    (h : ValidTrace n used tr) :
    executeTrace used tr = scan n used (tr.map Prod.fst) := by
  induction tr generalizing used with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨b,t⟩ := entry
    change (t = true ↔ Fresh n b used) ∧
      ValidTrace n (if t then b::used else used) tail at h
    have he : (used.all (fun c => decide (Nat.Coprime (n-b) (n-c))) = true)
        ↔ Fresh n b used := by
      simp only [List.all_eq_true, decide_eq_true_eq, Fresh]
    cases t
    · have hf : ¬ Fresh n b used := by
        intro hf
        have := h.1.mpr hf
        contradiction
      have hn : ¬ (used.all (fun c => decide (Nat.Coprime (n-b) (n-c))) = true) :=
        fun hh => hf (he.mp hh)
      simp only [executeTrace, Bool.false_eq_true, ite_false, List.map_cons, scan, hn]
      exact ih used h.2
    · have ht := he.mpr (h.1.mp rfl)
      simp only [executeTrace, ite_true, List.map_cons, scan, ht]
      exact ih (b::used) h.2
#print axioms trace_exact
end CausalCut
namespace CausalCut
def WitnessTrace (n : Nat) : List Nat → List (Nat × Bool) → Prop
  | _, [] => True
  | used, (b,t)::tail =>
    (if t then Fresh n b used else
      ∃ c ∈ used, ∃ g : Nat, 2 ≤ g ∧ g ∣ n-b ∧ g ∣ n-c) ∧
    WitnessTrace n (if t then b::used else used) tail
theorem witness_trace_valid (n : Nat) (used : List Nat) (tr : List (Nat × Bool))
    (h : WitnessTrace n used tr) : ValidTrace n used tr := by
  induction tr generalizing used with
  | nil => trivial
  | cons e tail ih =>
    obtain ⟨b,t⟩ := e
    cases t
    · change (∃ c ∈ used, ∃ g : Nat, 2 ≤ g ∧ g ∣ n-b ∧ g ∣ n-c) ∧
        WitnessTrace n used tail at h
      change (false = true ↔ Fresh n b used) ∧ ValidTrace n used tail
      refine ⟨?_, ih used h.2⟩
      constructor
      · intro hh; contradiction
      · intro hf
        obtain ⟨c,hc,g,hg,hd,he⟩ := h.1
        have hh := Nat.dvd_gcd hd he
        rw [hf c hc] at hh
        have := Nat.le_of_dvd (by decide : 0 < 1) hh
        omega
    · change Fresh n b used ∧ WitnessTrace n (b::used) tail at h
      change (true = true ↔ Fresh n b used) ∧ ValidTrace n (b::used) tail
      exact ⟨⟨fun _ => h.1, fun _ => rfl⟩, ih _ h.2⟩
theorem witness_trace_exact (n : Nat) (used : List Nat) (tr : List (Nat × Bool))
    (h : WitnessTrace n used tr) :
    executeTrace used tr = scan n used (tr.map Prod.fst) :=
  trace_exact n used tr (witness_trace_valid n used tr h)
#print axioms witness_trace_valid
#print axioms witness_trace_exact
end CausalCut
namespace CausalCut
theorem trace_exists (n : Nat) (used todo : List Nat) :
    ∃ tr : List (Nat × Bool), tr.map Prod.fst = todo ∧ ValidTrace n used tr := by
  induction todo generalizing used with
  | nil => exact ⟨[],rfl,True.intro⟩
  | cons b bs ih =>
    classical
    by_cases h : Fresh n b used
    · obtain ⟨tr,hm,hv⟩ := ih (b::used)
      exact ⟨(b,true)::tr, by simp [hm], ⟨⟨fun _ => h,fun _ => rfl⟩,hv⟩⟩
    · obtain ⟨tr,hm,hv⟩ := ih used
      refine ⟨(b,false)::tr, by simp [hm], ⟨?_,hv⟩⟩
      exact ⟨fun hh => by contradiction, fun hf => False.elim (h hf)⟩
#print axioms trace_exists
end CausalCut
namespace CausalCut
theorem witness_exists (n : Nat) (used todo : List Nat)
    (hb : ∀ b ∈ todo, b < n) :
    ∃ tr : List (Nat × Bool), tr.map Prod.fst = todo ∧ WitnessTrace n used tr := by
  induction todo generalizing used with
  | nil => exact ⟨[],rfl,True.intro⟩
  | cons b bs ih =>
    classical
    have ht : ∀ x ∈ bs, x < n := fun x hx => hb x (by simp [hx])
    by_cases h : Fresh n b used
    · obtain ⟨tr,hm,hv⟩ := ih (b::used) ht
      exact ⟨(b,true)::tr, by simp [hm], ⟨h,hv⟩⟩
    · obtain ⟨tr,hm,hv⟩ := ih used ht
      obtain ⟨c,hc,g,hg,hd,he,_⟩ :=
        scan_rejection n used bs b (hb b (by simp)) h
      exact ⟨(b,false)::tr, by simp [hm], ⟨⟨c,hc,g,hg,hd,he⟩,hv⟩⟩
def TraceDiverges : Prop :=
  ∀ C : Rat, ∃ N : Nat, ∀ n ≥ N,
    ∀ tr : List (Nat × Bool),
      tr.map Prod.fst = (List.range n |>.drop 1) →
      WitnessTrace n [0] tr → C < weight (executeTrace [0] tr)
theorem trace_divergence_equiv : TraceDiverges ↔ Diverges := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨tr,hm,hv⟩ := witness_exists n [0] (List.range n |>.drop 1)
      (fun b hb => List.mem_range.mp (List.mem_of_mem_drop hb))
    have hw := hN n hn tr hm hv
    rw [witness_trace_exact n [0] tr hv, hm] at hw
    exact hw
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,?_⟩
    intro n hn tr hm hv
    rw [witness_trace_exact n [0] tr hv, hm]
    exact hN n hn
#print axioms witness_exists
#print axioms trace_divergence_equiv
end CausalCut
namespace CausalCut
def TraceMiddleDiverges (P : Nat → Nat) : Prop :=
  ∀ C : Rat, ∃ N : Nat, ∀ Y ≥ N,
    ∀ tr : List (Nat × Bool),
      tr.map Prod.fst = (List.range (P Y) |>.drop 1) →
      WitnessTrace (P Y) [0] tr →
      C < weight ((executeTrace [0] tr).filter (fun a => Y < a && a*a < P Y))
theorem trace_middle_equiv (P : Nat → Nat) :
    TraceMiddleDiverges P ↔ PrimorialMiddleDiverges P := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,?_⟩
    intro Y hY
    obtain ⟨tr,hm,hv⟩ := witness_exists (P Y) [0] (List.range (P Y) |>.drop 1)
      (fun b hb => List.mem_range.mp (List.mem_of_mem_drop hb))
    have hw := hN Y hY tr hm hv
    rw [witness_trace_exact (P Y) [0] tr hv, hm] at hw
    exact hw
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,?_⟩
    intro Y hY tr hm hv
    rw [witness_trace_exact (P Y) [0] tr hv, hm]
    exact hN Y hY
#print axioms trace_middle_equiv
end CausalCut
namespace CausalCut
/-- If every possible earlier common divisor would have to contain
p, and p has not appeared, the candidate is forced. -/
theorem forced_by_local_factor (n b p : Nat) (used : List Nat)
    (hb : b < n)
    (hnew : ∀ c ∈ used, ¬ p ∣ n-c)
    (hlocal : ∀ g : Nat, 2 ≤ g → g ∣ n-b → g ≤ b → p ∣ g)
    (hearly : ∀ c ∈ used, c < b) : Fresh n b used := by
  apply (fresh_iff n b used hb).mpr
  intro c hc g hg hd he
  have hh := Nat.dvd_sub he hd
  rw [show n-c-(n-b) = b-c by have := hearly c hc; omega] at hh
  have hle := Nat.le_of_dvd (by have := hearly c hc; omega : 0 < b-c) hh
  exact hnew c hc (Nat.dvd_trans (hlocal g hg hd (by omega)) he)
#print axioms forced_by_local_factor
end CausalCut
namespace CausalCut
theorem forced_rough (n b : Nat) (used : List Nat)
    (hb : b < n)
    (hrough : ∀ g : Nat, 2 ≤ g → g ∣ n-b → b < g)
    (hearly : ∀ c ∈ used, c < b) : Fresh n b used := by
  apply (fresh_iff n b used hb).mpr
  intro c hc g hg hd he
  have hh := Nat.dvd_sub he hd
  rw [show n-c-(n-b) = b-c by have := hearly c hc; omega] at hh
  have hle := Nat.le_of_dvd (by have := hearly c hc; omega : 0 < b-c) hh
  have := hrough g hg hd
  omega
theorem forced_rough_step (n b : Nat) (used tail : List Nat)
    (hb : b < n)
    (hrough : ∀ g : Nat, 2 ≤ g → g ∣ n-b → b < g)
    (hearly : ∀ c ∈ used, c < b) :
    b ∈ scan n used (b::tail) := by
  have hf := forced_rough n b used hb hrough hearly
  have ht : used.all (fun c => decide (Nat.Coprime (n-b) (n-c))) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact hf
  simp only [scan, ht, ite_true]
  exact scan_preserves n (b::used) tail b (by simp)
#print axioms forced_rough
#print axioms forced_rough_step
end CausalCut
namespace CausalCut
def Rough (n b : Nat) : Prop :=
  ∀ g : Nat, 2 ≤ g → g ∣ n-b → b < g
theorem rough_global (n : Nat) (used todo : List Nat)
    (hord : todo.Pairwise (· < ·))
    (hbefore : ∀ c ∈ used, ∀ b ∈ todo, c < b)
    (hbound : ∀ b ∈ todo, b < n) :
    ∀ b ∈ todo, Rough n b → b ∈ scan n used todo := by
  induction todo generalizing used with
  | nil => simp
  | cons a tail ih =>
    intro b hb hr
    have hp := List.pairwise_cons.mp hord
    have ha := hbound a (by simp)
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact forced_rough_step n b used tail ha hr
        (fun c hc => hbefore c hc b (by simp))
    · simp only [scan]
      split
      · apply ih (a::used) hp.2
        · intro c hc d hd
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact hp.1 d hd
          · exact hbefore c hc d (by simp [hd])
        · exact fun d hd => hbound d (by simp [hd])
        · exact hb
        · exact hr
      · exact ih used hp.2 (fun c hc d hd => hbefore c hc d (by simp [hd]))
          (fun d hd => hbound d (by simp [hd])) b hb hr
#print axioms rough_global
end CausalCut
namespace CausalCut
theorem rough_anchored (n b : Nat) (hb : b ∈ (List.range n |>.drop 1))
    (hr : Rough n b) : b ∈ Anchored n := by
  apply rough_global n [0] _ _ _ _ b hb hr
  · exact (List.pairwise_lt_range).drop
  · intro c hc d hd
    have hc0 : c = 0 := by simpa using hc
    subst c
    have hh := List.mem_of_mem_drop hd
    have hn := List.mem_range.mp hh
    cases n with
    | zero => omega
    | succ n =>
      rw [List.range_succ_eq_map] at hd
      simp at hd
      omega
  · exact fun d hd => List.mem_range.mp (List.mem_of_mem_drop hd)
#print axioms rough_anchored
end CausalCut
namespace CausalCut
def scaledWeight (K : Nat) (xs : List Nat) : Nat :=
  (xs.map (fun a => if a = 0 then 0 else K / a)).sum
theorem scaledWeight_append (K : Nat) (xs ys : List Nat) :
    scaledWeight K (xs ++ ys) = scaledWeight K xs + scaledWeight K ys := by
  simp [scaledWeight, List.sum_append]
theorem scaledWeight_member (K a : Nat) (xs : List Nat)
    (ha : a ∈ xs) (hp : a ≠ 0) : K / a ≤ scaledWeight K xs := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.mem_cons] at ha
    simp only [scaledWeight, List.map_cons, List.sum_cons]
    rcases ha with rfl | ha
    · simp [hp]
    · have hh := ih ha
      unfold scaledWeight at hh
      omega
theorem rough_scaled_lower (n b K : Nat)
    (hb : b ∈ (List.range n |>.drop 1)) (hp : b ≠ 0)
    (hr : Rough n b) : K / b ≤ scaledWeight K (Anchored n) :=
  scaledWeight_member K b _ (rough_anchored n b hb hr) hp
#print axioms scaledWeight_append
#print axioms scaledWeight_member
#print axioms rough_scaled_lower
end CausalCut
namespace CausalCut
theorem scaledWeight_filter_le (K : Nat) (xs : List Nat) (f : Nat → Bool) :
    scaledWeight K (xs.filter f) ≤ scaledWeight K xs := by
  induction xs with
  | nil => simp [scaledWeight]
  | cons a as ih =>
    simp only [List.filter_cons]
    split <;> simp only [scaledWeight, List.map_cons, List.sum_cons] at *
    · omega
    · omega
#print axioms scaledWeight_filter_le
end CausalCut

namespace CausalCut

/-- A unique possible small collision factor must be acquired by
the time the current candidate is processed. This theorem is purely
arithmetic and does not assert that the current candidate is accepted. -/
theorem forced_factor_deadline_step
    (n b p : Nat) (used tail : List Nat)
    (hb : b < n) (hp : 2 ≤ p) (hpb : p ∣ n-b)
    (hearly : ∀ c ∈ used, c < b)
    (hlocal : ∀ g : Nat, 2 ≤ g → g ∣ n-b → g ≤ b → p ∣ g) :
    Consumed n (scan n used (b::tail)) p := by
  by_cases hused : Consumed n used p
  · exact consumed_monotone n used (b::tail) p hused
  · have hnew : ∀ c ∈ used, ¬ p ∣ n-c := by
      intro c hc hdiv
      exact hused ⟨hp,c,hc,hdiv⟩
    have hf := forced_by_local_factor n b p used hb hnew hlocal hearly
    have ht : used.all (fun c => decide (Nat.Coprime (n-b) (n-c))) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      exact hf
    simp only [scan, ht, ite_true]
    exact ⟨hp,b,scan_preserves n (b::used) tail b (by simp),hpb⟩

#print axioms forced_factor_deadline_step
end CausalCut

namespace CausalCut

theorem forced_factor_deadline_global
    (n p : Nat) (used todo : List Nat)
    (hord : todo.Pairwise (· < ·))
    (hbefore : ∀ c ∈ used, ∀ b ∈ todo, c < b)
    (hbound : ∀ b ∈ todo, b < n) :
    ∀ b ∈ todo,
      2 ≤ p → p ∣ n-b →
      (∀ g : Nat, 2 ≤ g → g ∣ n-b → g ≤ b → p ∣ g) →
      Consumed n (scan n used todo) p := by
  induction todo generalizing used with
  | nil => simp
  | cons a tail ih =>
    intro b hb hp hpb hlocal
    have hpair := List.pairwise_cons.mp hord
    have ha := hbound a (by simp)
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact forced_factor_deadline_step n b p used tail ha hp hpb
        (fun c hc => hbefore c hc b (by simp)) hlocal
    · simp only [scan]
      split
      · apply ih (a::used) hpair.2
          (by
            intro c hc d hd
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · exact hpair.1 d hd
            · exact hbefore c hc d (by simp [hd]))
          (fun d hd => hbound d (by simp [hd]))
          b hb hp hpb hlocal
      · exact ih used hpair.2
          (fun c hc d hd => hbefore c hc d (by simp [hd]))
          (fun d hd => hbound d (by simp [hd]))
          b hb hp hpb hlocal

theorem forced_factor_prefix_owner
    (n b p : Nat) (used todo : List Nat)
    (hord : todo.Pairwise (· < ·))
    (hbefore : ∀ c ∈ used, ∀ d ∈ todo, c < d)
    (hbound : ∀ d ∈ todo, d < n)
    (hmem : b ∈ todo) (hp : 2 ≤ p) (hpb : p ∣ n-b)
    (hlocal : ∀ g : Nat, 2 ≤ g → g ∣ n-b → g ≤ b → p ∣ g)
    (hprefix : ∀ d ∈ todo, d ≤ b)
    (hused : ∀ c ∈ used, c ≤ b) :
    ∃ c ∈ scan n used todo, c ≤ b ∧ p ∣ n-c := by
  obtain ⟨_,c,hc,hpc⟩ :=
    forced_factor_deadline_global n p used todo hord hbefore hbound
      b hmem hp hpb hlocal
  have hpart := scan_subset n used todo c hc
  have hcb : c ≤ b := by
    rcases hpart with hh | hh
    · exact hused c hh
    · exact hprefix c hh
  exact ⟨c,hc,hcb,hpc⟩
#print axioms forced_factor_deadline_global
#print axioms forced_factor_prefix_owner
end CausalCut

namespace CausalCut

theorem forced_factor_deadline_step_owner
    (n b p : Nat) (used tail : List Nat)
    (hb : b < n) (hp : 2 ≤ p) (hpb : p ∣ n-b)
    (hearly : ∀ c ∈ used, c < b)
    (hlocal : ∀ g : Nat, 2 ≤ g → g ∣ n-b → g ≤ b → p ∣ g) :
    ∃ c ∈ scan n used (b::tail), c ≤ b ∧ p ∣ n-c := by
  by_cases hused : Consumed n used p
  · obtain ⟨_,c,hc,hdiv⟩ := hused
    exact ⟨c,scan_preserves n used (b::tail) c hc,
      Nat.le_of_lt (hearly c hc),hdiv⟩
  · have hnew : ∀ c ∈ used, ¬ p ∣ n-c := by
      intro c hc hdiv
      exact hused ⟨hp,c,hc,hdiv⟩
    have hf := forced_by_local_factor n b p used hb hnew hlocal hearly
    have ht : used.all (fun c => decide (Nat.Coprime (n-b) (n-c))) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      exact hf
    have hmem : b ∈ scan n used (b::tail) := by
      simp only [scan, ht, ite_true]
      exact scan_preserves n (b::used) tail b (by simp)
    exact ⟨b,hmem,Nat.le_refl _,hpb⟩

theorem forced_factor_deadline_global_owner
    (n p : Nat) (used todo : List Nat)
    (hord : todo.Pairwise (· < ·))
    (hbefore : ∀ c ∈ used, ∀ b ∈ todo, c < b)
    (hbound : ∀ b ∈ todo, b < n) :
    ∀ b ∈ todo,
      2 ≤ p → p ∣ n-b →
      (∀ g : Nat, 2 ≤ g → g ∣ n-b → g ≤ b → p ∣ g) →
      ∃ c ∈ scan n used todo, c ≤ b ∧ p ∣ n-c := by
  induction todo generalizing used with
  | nil => simp
  | cons a tail ih =>
    intro b hb hp hpb hlocal
    have hpair := List.pairwise_cons.mp hord
    have ha := hbound a (by simp)
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact forced_factor_deadline_step_owner n b p used tail ha hp hpb
        (fun c hc => hbefore c hc b (by simp)) hlocal
    · simp only [scan]
      split
      · apply ih (a::used) hpair.2
          (by
            intro c hc d hd
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · exact hpair.1 d hd
            · exact hbefore c hc d (by simp [hd]))
          (fun d hd => hbound d (by simp [hd]))
          b hb hp hpb hlocal
      · exact ih used hpair.2
          (fun c hc d hd => hbefore c hc d (by simp [hd]))
          (fun d hd => hbound d (by simp [hd]))
          b hb hp hpb hlocal

#print axioms forced_factor_deadline_step_owner
#print axioms forced_factor_deadline_global_owner
end CausalCut

namespace CausalCut

/-- An exact arithmetic acquisition deadline, with an actual owner
rather than merely a resource-saturation statement. -/
theorem factor_deadline_anchored
    (n b p : Nat)
    (hb : b ∈ (List.range n |>.drop 1))
    (hp : 2 ≤ p) (hpb : p ∣ n-b)
    (hlocal : ∀ g : Nat, 2 ≤ g → g ∣ n-b → g ≤ b → p ∣ g) :
    ∃ c ∈ Anchored n, c ≤ b ∧ p ∣ n-c := by
  apply forced_factor_deadline_global_owner n p [0] _ _ _ _ b hb hp hpb hlocal
  · exact (List.pairwise_lt_range).drop
  · intro c hc d hd
    have hc0 : c = 0 := by simpa using hc
    subst c
    have hn := List.mem_range.mp (List.mem_of_mem_drop hd)
    cases n with
    | zero => omega
    | succ n =>
      rw [List.range_succ_eq_map] at hd
      simp at hd
      omega
  · exact fun d hd => List.mem_range.mp (List.mem_of_mem_drop hd)

/-- If the factor is not already owned by the anchor, its acquisition
before the deadline forces a reciprocal contribution at least 1/b,
certified using integer-scaled arithmetic. -/
theorem factor_deadline_scaled_cost
    (n b p K : Nat)
    (hb : b ∈ (List.range n |>.drop 1))
    (hp : 2 ≤ p) (hpb : p ∣ n-b) (hnot : ¬ p ∣ n)
    (hlocal : ∀ g : Nat, 2 ≤ g → g ∣ n-b → g ≤ b → p ∣ g) :
    K / b ≤ scaledWeight K (Anchored n) := by
  obtain ⟨c,hc,hcb,hpc⟩ :=
    factor_deadline_anchored n b p hb hp hpb hlocal
  have hc0 : c ≠ 0 := by
    intro hz
    subst c
    simpa using hnot hpc
  have hpos : 0 < c := Nat.pos_of_ne_zero hc0
  have hw := scaledWeight_member K c (Anchored n) hc hc0
  exact Nat.le_trans (Nat.div_le_div_left hcb hpos) hw

#print axioms factor_deadline_anchored
#print axioms factor_deadline_scaled_cost
end CausalCut

namespace CausalCut

/-- Two coprime prime resources whose product exceeds the input
cannot be held by the same accepted translate. -/
theorem large_factor_owner_separation
    (n c p q : Nat)
    (hc : c < n) (hpq : Nat.Coprime p q)
    (hpc : p ∣ n-c) (hqc : q ∣ n-c) (hlarge : n < p*q) : False := by
  have hdiv : p*q ∣ n-c :=
    hpq.mul_dvd_of_dvd_of_dvd hpc hqc
  have hle := Nat.le_of_dvd (by omega : 0 < n-c) hdiv
  omega

/-- Separate acquisition deadlines must have distinct owners if
their prime resources cannot coexist in one translate. -/
theorem separated_factor_deadline_owners
    (n b₁ b₂ p q : Nat)
    (hb₁ : b₁ ∈ (List.range n |>.drop 1))
    (hb₂ : b₂ ∈ (List.range n |>.drop 1))
    (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpb : p ∣ n-b₁) (hqb : q ∣ n-b₂)
    (hloc₁ : ∀ g : Nat, 2 ≤ g → g ∣ n-b₁ → g ≤ b₁ → p ∣ g)
    (hloc₂ : ∀ g : Nat, 2 ≤ g → g ∣ n-b₂ → g ≤ b₂ → q ∣ g)
    (hpq : Nat.Coprime p q) (hlarge : n < p*q) :
    ∃ c ∈ Anchored n, ∃ d ∈ Anchored n,
       c ≠ d ∧ c ≤ b₁ ∧ d ≤ b₂ ∧ p ∣ n-c ∧ q ∣ n-d := by
  obtain ⟨c,hc,hcb,hpc⟩ := factor_deadline_anchored n b₁ p hb₁ hp hpb hloc₁
  obtain ⟨d,hd,hdb,hqd⟩ := factor_deadline_anchored n b₂ q hb₂ hq hqb hloc₂
  have hbnd : b₁ < n := List.mem_range.mp (List.mem_of_mem_drop hb₁)
  have hneq : c ≠ d := by
    intro heq
    subst d
    exact large_factor_owner_separation n c p q (by omega) hpq hpc hqd hlarge
  exact ⟨c,hc,d,hd,hneq,hcb,hdb,hpc,hqd⟩

#print axioms large_factor_owner_separation
#print axioms separated_factor_deadline_owners
end CausalCut

namespace CausalCut

/-- Two distinct, nonzero accepted offsets contribute additively
to the exact integer-scaled reciprocal weight. -/
theorem scaledWeight_two_members (K a b : Nat) (xs : List Nat)
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    K/a + K/b ≤ scaledWeight K xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    simp only [scaledWeight, List.map_cons, List.sum_cons]
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact False.elim (hne rfl)
      · have hh := scaledWeight_member K b xs hb hb0
        unfold scaledWeight at hh
        simp [ha0]
        omega
    · rcases hb with rfl | hb
      · have hh := scaledWeight_member K a xs ha ha0
        unfold scaledWeight at hh
        simp [hb0]
        omega
      · have hh := ih ha hb
        unfold scaledWeight at hh
        omega

/-- An additive two-deadline lower bound. The product barrier certifies
that the two factor acquisitions cannot be charged to one owner. -/
theorem separated_factor_deadline_scaled_cost
    (n b₁ b₂ p q K : Nat)
    (hb₁ : b₁ ∈ (List.range n |>.drop 1))
    (hb₂ : b₂ ∈ (List.range n |>.drop 1))
    (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpb : p ∣ n-b₁) (hqb : q ∣ n-b₂)
    (hloc₁ : ∀ g : Nat, 2 ≤ g → g ∣ n-b₁ → g ≤ b₁ → p ∣ g)
    (hloc₂ : ∀ g : Nat, 2 ≤ g → g ∣ n-b₂ → g ≤ b₂ → q ∣ g)
    (hpq : Nat.Coprime p q) (hlarge : n < p*q)
    (hnotp : ¬ p ∣ n) (hnotq : ¬ q ∣ n) :
    K/b₁ + K/b₂ ≤ scaledWeight K (Anchored n) := by
  obtain ⟨c,hc,d,hd,hneq,hcb,hdb,hpc,hqd⟩ :=
    separated_factor_deadline_owners n b₁ b₂ p q hb₁ hb₂
      hp hq hpb hqb hloc₁ hloc₂ hpq hlarge
  have hc0 : c ≠ 0 := by
    intro hz
    subst c
    exact hnotp hpc
  have hd0 : d ≠ 0 := by
    intro hz
    subst d
    exact hnotq hqd
  have hw := scaledWeight_two_members K c d (Anchored n)
    hc hd hneq hc0 hd0
  have h₁ : K / b₁ ≤ K / c := Nat.div_le_div_left hcb (Nat.pos_of_ne_zero hc0)
  have h₂ : K / b₂ ≤ K / d := Nat.div_le_div_left hdb (Nat.pos_of_ne_zero hd0)
  omega

#print axioms scaledWeight_two_members
#print axioms separated_factor_deadline_scaled_cost
end CausalCut
