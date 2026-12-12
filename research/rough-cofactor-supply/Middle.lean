import Supply

namespace PrimeCapacity

/-- A factor p of n-c forces c congruent to the residue of n modulo p.
In particular, if n%p > Y, then no owner of p can appear at c≤Y. -/
theorem residue_excludes_early_owner
    (n c p Y : Nat) (hc : c < n)
    (hdiv : p ∣ n-c) (hres : Y < n % p) :
    Y < c := by
  have hn : n-c+c = n := Nat.sub_add_cancel (by omega)
  have hmod : n%p = c%p := by
    rw [←hn, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv]
    simp
  have hle : c%p ≤ c := Nat.mod_le _ _
  omega

/-- A rough-cofactor deadline with arithmetic residue and square
conditions forces a selected owner in the strict middle band.
No primorial assumption or actual greedy ownership hypothesis. -/
theorem certified_middle_owner (n Y Q : Nat) (x : Nat × Nat)
    (hcert : CertifiedDeadline n Q x)
    (hres : Y < n % x.1) (hsq : x.2*x.2 < n) :
    ∃ c ∈ CausalCut.Middle n Y, 0 < c ∧
      c ≤ x.2 ∧ c < n ∧ x.1 ∣ n-c := by
  obtain ⟨c,hc,hcb,hdiv⟩ :=
    CausalCut.factor_deadline_anchored n x.2 x.1
      hcert.1 hcert.2.1 hcert.2.2.1 hcert.2.2.2.2.1
  have hb_lt : x.2 < n :=
    List.mem_range.mp (List.mem_of_mem_drop hcert.1)
  have hc_lt : c < n := Nat.lt_of_le_of_lt hcb hb_lt
  have hY : Y < c :=
    residue_excludes_early_owner n c x.1 Y hc_lt hdiv hres
  have hsqc : c*c < n := by
    have hmul : c*c ≤ x.2*x.2 := Nat.mul_le_mul hcb hcb
    omega
  have hmid : c ∈ CausalCut.Middle n Y := by
    simp [CausalCut.Middle, List.mem_filter, hc, hY, hsqc]
  exact ⟨c,hmid,by omega,hcb,hc_lt,hdiv⟩

/-- Concrete rough-product specialization of the general middle owner. -/
theorem rough_product_middle_owner (n Y Q : Nat) (x : Nat × Nat)
    (h : RoughProductDeadline n Q x)
    (hres : Y < n % x.1) (hsq : x.2*x.2 < n) :
    ∃ c ∈ CausalCut.Middle n Y, 0 < c ∧
      c ≤ x.2 ∧ c < n ∧ x.1 ∣ n-c :=
  certified_middle_owner n Y Q x (rough_product_certified n Q x h)
    hres hsq

/-- Transport arbitrary deadline witnesses into one weighted owner
budget. The map assigning each claim its actual owner is constructed
inside the proof; it is not a hypothesis. -/
theorem witnessed_deadline_mass
    (n Q R K : Nat) (owners : List Nat)
    (claims : List (Nat × Nat))
    (hQ : 0 < Q) (hheight : n < Q^(R+1))
    (hpair : claims.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (hwitness : ∀ x ∈ claims, ∃ c ∈ owners,
      0 < c ∧ c ≤ x.2 ∧ c < n ∧ x.1 ∣ n-c)
    (hmin : ∀ x ∈ claims, Q ≤ x.1) :
    (claims.map (fun x => K / x.2)).sum ≤
      R * CausalCut.scaledWeight K owners := by
  classical
  let assign : Nat × Nat → Nat := fun x =>
    if hx : x ∈ claims then Classical.choose (hwitness x hx) else 0
  have hspec (x : Nat × Nat) (hx : x ∈ claims) :
      assign x ∈ owners ∧ 0 < assign x ∧
      assign x ≤ x.2 ∧ assign x < n ∧ x.1 ∣ n-assign x := by
    dsimp [assign]
    rw [dite_eq_left hx]
    exact Classical.choose_spec (hwitness x hx)
  have howner : ∀ x ∈ claims, assign x ∈ owners :=
    fun x hx => (hspec x hx).1
  have hpositive : ∀ x ∈ claims, 0 < assign x :=
    fun x hx => (hspec x hx).2.1
  have hunder : ∀ x ∈ claims, assign x < n :=
    fun x hx => (hspec x hx).2.2.2.1
  have hdeadline : ∀ x ∈ claims, assign x ≤ x.2 :=
    fun x hx => (hspec x hx).2.2.1
  have hdiv : ∀ x ∈ claims, x.1 ∣ n-assign x :=
    fun x hx => (hspec x hx).2.2.2.2
  exact factor_deadline_mass_budget n K Q R owners claims assign
    hQ hheight hpair howner hpositive hunder hdeadline hdiv hmin

/-- A full STRICT-MIDDLE mass bridge: many certified deadlines with
n%p>Y and b²<n force reciprocal cost in selected offsets Y<c<c²<n.
There is no assumption about primorials, sieve density, or greedy
choices; the only open step is proving adequate arithmetic supply. -/
theorem certified_middle_mass
    (n Y Q R K : Nat) (claims : List (Nat × Nat))
    (hQ : 0 < Q) (hheight : n < Q^(R+1))
    (hpair : claims.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (hcert : ∀ x ∈ claims, CertifiedDeadline n Q x ∧
      Y < n % x.1 ∧ x.2*x.2 < n) :
    (claims.map (fun x => K / x.2)).sum ≤
      R * CausalCut.scaledWeight K (CausalCut.Middle n Y) := by
  apply witnessed_deadline_mass n Q R K (CausalCut.Middle n Y)
    claims hQ hheight hpair
  · intro x hx
    obtain ⟨h,hres,hsq⟩ := hcert x hx
    exact certified_middle_owner n Y Q x h hres hsq
  · intro x hx
    exact (hcert x hx).1.2.2.2.2.2

/-- Explicit semiprime/rough-cofactor specialization. -/
theorem rough_product_middle_mass
    (n Y Q R K : Nat) (claims : List (Nat × Nat))
    (hQ : 0 < Q) (hheight : n < Q^(R+1))
    (hpair : claims.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (hcert : ∀ x ∈ claims, RoughProductDeadline n Q x ∧
      Y < n % x.1 ∧ x.2*x.2 < n) :
    (claims.map (fun x => K / x.2)).sum ≤
      R * CausalCut.scaledWeight K (CausalCut.Middle n Y) := by
  apply certified_middle_mass n Y Q R K claims hQ hheight hpair
  intro x hx
  obtain ⟨h,hres,hsq⟩ := hcert x hx
  exact ⟨rough_product_certified n Q x h,hres,hsq⟩

#print axioms residue_excludes_early_owner
#print axioms certified_middle_owner
#print axioms rough_product_middle_owner
#print axioms witnessed_deadline_mass
#print axioms certified_middle_mass
#print axioms rough_product_middle_mass

end PrimeCapacity
