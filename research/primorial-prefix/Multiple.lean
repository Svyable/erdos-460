import Prime
import Middle

namespace PrimeCapacity

/-- No positive accepted offset can share a divisor >1 with n.
This holds for arbitrary anchors, with no primorial hypothesis. -/
theorem accepted_offset_coprime_to_anchor (n c : Nat)
    (hc : c ∈ CausalCut.Anchored n) (hnonzero : c ≠ 0) :
    Nat.Coprime c n := by
  apply Classical.byContradiction
  intro hn
  let g := Nat.gcd c n
  have hpos : 0 < g :=
    Nat.gcd_pos_of_pos_left n (by omega)
  have hg : 2 ≤ g := by omega
  have hpc : g ∣ c := Nat.gcd_dvd_left c n
  have hpn : g ∣ n := Nat.gcd_dvd_right c n
  have htrans : g ∣ n-c := Nat.dvd_sub hpn hpc
  have hzero : c = 0 :=
    CausalCut.anchored_unique n (List.range n |>.drop 1)
      g hg hpn c hc htrans
  exact hnonzero hzero

/-- Any anchor divisible by P(Y), not merely n=P(Y), has NO
accepted offsets from 2 through Y. The claim is global in n. -/
theorem primorial_multiple_no_early_owners
    (n Y c : Nat)
    (hmultiple : CausalCut.primorial Y ∣ n)
    (hc : c ∈ CausalCut.Anchored n)
    (hcle : c ≤ Y) :
    c = 0 ∨ c = 1 := by
  by_cases hsmall : c < 2
  · omega
  · obtain ⟨p,hp,hpc,hpP⟩ :=
      primorial_shared_factor Y c (by omega) hcle
    have hpn : p ∣ n := Nat.dvd_trans hpP hmultiple
    have htrans : p ∣ n-c := Nat.dvd_sub hpn hpc
    have hzero : c = 0 :=
      CausalCut.anchored_unique n (List.range n |>.drop 1)
        p hp hpn c hc htrans
    exact Or.inl hzero

/-- Offset 1 is selected in every anchored greedy scan with n≥2.
Its translate n-1 is always coprime to the anchor and all
nontrivial possible collision divisors exceed offset 1. -/
theorem one_in_anchored (n : Nat) (hn : 2 ≤ n) :
    1 ∈ CausalCut.Anchored n := by
  have hmem : 1 ∈ (List.range n |>.drop 1) := by
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ k =>
        simp [List.range_succ_eq_map]
  apply CausalCut.rough_anchored n 1 hmem
  intro g hg _hd
  omega

/-- For Y≥1 and n a positive primorial multiple, factors
with an owner at offset ≤Y are EXACTLY those dividing
the anchor n or its first selected translate n-1. -/
def EarlyOwned (n Y p : Nat) : Prop :=
  ∃ c ∈ CausalCut.Anchored n, c ≤ Y ∧ p ∣ n-c

theorem primorial_multiple_early_owned_iff (n Y p : Nat)
    (hmultiple : CausalCut.primorial Y ∣ n)
    (hn : 2 ≤ n) (hY : 1 ≤ Y) :
    EarlyOwned n Y p ↔ p ∣ n ∨ p ∣ n-1 := by
  constructor
  · rintro ⟨c,hc,hcY,hpc⟩
    rcases primorial_multiple_no_early_owners n Y c hmultiple
      hc hcY with hzero | hone
    · subst c
      exact Or.inl (by simpa using hpc)
    · subst c
      exact Or.inr hpc
  · intro h
    rcases h with hzero | hone
    · have hmem : 0 ∈ CausalCut.Anchored n :=
        CausalCut.scan_preserves n [0] (List.range n |>.drop 1)
          0 (by simp)
      exact ⟨0,hmem,by omega,by simpa using hzero⟩
    · exact ⟨1,one_in_anchored n hn,hY,hone⟩

/-- The restricted-prime obstruction from owner 1 is exact:
if p does not divide n-1, it cannot be acquired before the
Y cutoff at ANY multiple n of the primorial P(Y). -/
theorem primorial_multiple_certified_middle_owner
    (n Y Q : Nat) (x : Nat × Nat)
    (hmultiple : CausalCut.primorial Y ∣ n)
    (hcert : CertifiedDeadline n Q x)
    (hnot1 : ¬ x.1 ∣ n-1)
    (hsq : x.2*x.2 < n) :
    ∃ c ∈ CausalCut.Middle n Y,
      0 < c ∧ c ≤ x.2 ∧ c < n ∧ x.1 ∣ n-c := by
  obtain ⟨c,hc,hcb,hdiv⟩ :=
    CausalCut.factor_deadline_anchored n x.2 x.1
      hcert.1 hcert.2.1 hcert.2.2.1 hcert.2.2.2.2.1
  have hb_lt : x.2 < n :=
    List.mem_range.mp (List.mem_of_mem_drop hcert.1)
  have hc_lt : c < n := Nat.lt_of_le_of_lt hcb hb_lt
  have hpos : 0 < c := by
    by_cases hz : c = 0
    · subst c
      exact False.elim (hcert.2.2.2.1 (by simpa using hdiv))
    · omega
  have hlate : Y < c := by
    by_cases hle : c ≤ Y
    · rcases primorial_multiple_no_early_owners n Y c hmultiple
        hc hle with hzero | hone
      · omega
      · subst c
        exact False.elim (hnot1 hdiv)
    · omega
  have hsqc : c*c < n := by
    have hmul : c*c ≤ x.2*x.2 := Nat.mul_le_mul hcb hcb
    omega
  have hmid : c ∈ CausalCut.Middle n Y := by
    simp [CausalCut.Middle, List.mem_filter, hc, hlate, hsqc]
  exact ⟨c,hmid,hpos,hcb,hc_lt,hdiv⟩

/-- Actual greedy strict-middle mass at ANY multiple of P(Y).
Neither a residue lower bound nor an asserted owner map appears. -/
theorem primorial_multiple_certified_middle_mass
    (n Y Q R K : Nat) (claims : List (Nat × Nat))
    (hmultiple : CausalCut.primorial Y ∣ n)
    (hQ : 0 < Q) (hheight : n < Q^(R+1))
    (hpair : claims.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (hcert : ∀ x ∈ claims,
      CertifiedDeadline n Q x ∧
      ¬ x.1 ∣ n-1 ∧ x.2*x.2 < n) :
    (claims.map (fun x => K / x.2)).sum ≤
      R * CausalCut.scaledWeight K (CausalCut.Middle n Y) := by
  apply witnessed_deadline_mass n Q R K
    (CausalCut.Middle n Y) claims hQ hheight hpair
  · intro x hx
    obtain ⟨h,hnot1,hsq⟩ := hcert x hx
    exact primorial_multiple_certified_middle_owner n Y Q x hmultiple
      h hnot1 hsq
  · intro x hx
    exact (hcert x hx).1.2.2.2.2.2

#print axioms accepted_offset_coprime_to_anchor
#print axioms primorial_multiple_no_early_owners
#print axioms one_in_anchored
#print axioms primorial_multiple_early_owned_iff
#print axioms primorial_multiple_certified_middle_owner
#print axioms primorial_multiple_certified_middle_mass

end PrimeCapacity
