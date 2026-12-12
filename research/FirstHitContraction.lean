import AcquisitionFixedPoint
import Lean

set_option autoImplicit false
set_option warningAsError true
namespace Erdos460.Acquisition

def residue (n p : Nat) : Nat := n % p

theorem residue_hit {n p : Nat} : p ∣ n - residue n p := by
  have h := Nat.mod_add_div n p
  have he : n - residue n p = p * (n / p) := by
    unfold residue
    omega
  rw [he]
  exact Nat.dvd_mul_right p (n / p)

theorem residue_le_hit {n p d : Nat} (hd : d ≤ n)
    (hp : p ∣ n-d) : residue n p ≤ d := by
  have he : n = (n-d)+d := by omega
  have hm := Nat.mod_eq_zero_of_dvd hp
  have hmod : n % p = d % p := by
    calc
      n % p = ((n-d)+d) % p := congrArg (fun z => z % p) he
      _ = d % p := by rw [Nat.add_mod,hm,Nat.zero_add,Nat.mod_mod]
  unfold residue
  rw [hmod]
  exact Nat.mod_le _ _

theorem residue_lt_prime {n p : Nat} (hp : Prime p) :
    residue n p < p := Nat.mod_lt _ (by have := hp.1; omega)

theorem owner_residue_le {n p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (ht : tau p < n) :
    residue n p ≤ tau p :=
  residue_le_hit (by omega) (h.incidence p hp ht)

theorem eligible_owner_positive {n d q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (ht : tau q < d)
    (hd : d < n) (hqdiv : q ∣ n-d) (he : Nat.Coprime (n-d) n) :
    0 < tau q := by
  by_cases hz : tau q = 0
  · have hn := h.incidence q hq (by omega)
    rw [hz,Nat.sub_zero] at hn
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd hq.1 hqdiv hn he)
  · omega

theorem owner_anchor_coprime {n q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (h0 : 0 < tau q)
    (ht : tau q < n) : Nat.Coprime (n-tau q) n := by
  have hs := ledger_to_schedule h
  have hf := ((hs.owns q hq _ ht).mp rfl).1
  have hg := schedule_to_greedy hs
  have hzero := greedy_zero hg (by omega)
  have hc := ((hg _).mp hf).2 0 h0 hzero
  simpa only [Nat.sub_zero] using hc

theorem eligible_offset_odd {n d : Nat} (he : 2 ∣ n)
    (hc : Nat.Coprime (n-d) n) : d % 2 = 1 := by
  by_cases h : d % 2 = 1
  · exact h
  · have hdiv : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
      (Nat.dvd_sub he hdiv) he hc)

theorem eligible_delayed_stride {n d p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (he : 2 ∣ n) (hd : d < n)
    (hp : Prime p) (hpd : p ∣ n-d) (ht : d < tau p)
    (hc : Nat.Coprime (n-d) n) :
    ∃ q, Prime q ∧ q ≠ p ∧ q ∣ n-d ∧ 0 < tau q ∧ tau q < d ∧
      2*q ∣ d-tau q ∧ tau q + 2*q ≤ d := by
  obtain ⟨q,hq,hne,hqd,hqt,_⟩ := delayed_gap h hd hp hpd ht
  have hq0 := eligible_owner_positive h hq hqt hd hqd hc
  have hqmark := h.incidence q hq (by omega)
  have hgap := Nat.dvd_sub hqmark hqd
  rw [show n-tau q-(n-d)=d-tau q by omega] at hgap
  have hodd := eligible_offset_odd he hc
  have hoddq := eligible_offset_odd he (owner_anchor_coprime h hq hq0 (by omega))
  have h2gap : 2 ∣ d-tau q := Nat.dvd_of_mod_eq_zero (by omega)
  have hcop : Nat.Coprime 2 q :=
    (Nat.Coprime.coprime_dvd_right he (Nat.Coprime.coprime_dvd_left hqd hc)).symm
  have hs := hcop.mul_dvd_of_dvd_of_dvd h2gap hgap
  have hh := Nat.le_of_dvd (by omega : 0 < d-tau q) hs
  exact ⟨q,hq,hne,hqd,hq0,hqt,hs,by omega⟩

/-- A delayed eligible *first* hit contracts the next blocker residue
by a strict factor of three, not merely by a positive additive gap.
The blocker is an actual positive earlier owner and a smaller prime. -/
theorem first_hit_contraction {n p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (he : 2 ∣ n) (hp : Prime p)
    (hrn : residue n p < n) (ht : residue n p < tau p)
    (hc : Nat.Coprime (n-residue n p) n) :
    ∃ q, Prime q ∧ q < p ∧ ¬ q ∣ n ∧
      0 < residue n q ∧ residue n q ≤ tau q ∧
      tau q + 2*q ≤ residue n p ∧
      3*residue n q < residue n p := by
  obtain ⟨q,hq,_,hqd,hq0,hqt,_,hstride⟩ :=
    eligible_delayed_stride h he hrn hp residue_hit ht hc
  have hqp := residue_lt_prime (n := n) hp
  have hqr := residue_lt_prime (n := n) hq
  have hqo := owner_residue_le h hq (by omega)
  have hn : ¬ q ∣ n := fun hqn =>
    Nat.not_coprime_of_dvd_of_dvd hq.1 hqd hqn hc
  have hpos : 0 < residue n q := by
    unfold residue
    by_cases hh : n % q = 0
    · exact False.elim (hn (Nat.dvd_of_mod_eq_zero hh))
    · omega
  exact ⟨q,hq,by omega,hn,hpos,hqo,hstride,by omega⟩

/-- In the initial wheel, even the first eligible occurrence beyond
the next omitted prime is prompt until there is space for two strides
of a genuinely unreserved prime. -/
theorem early_first_hit_prompt {n p Y : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (he : 2 ∣ n) (hp : Prime p)
    (hrn : residue n p < n) (hc : Nat.Coprime (n-residue n p) n)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hshort : residue n p < 2*(Y+1)+1) :
    tau p = residue n p := by
  have hb := h.bounded p
  by_cases ht : residue n p < tau p
  · obtain ⟨q,hq,_,hn,hpos,hqr,hstride,_⟩ :=
      first_hit_contraction h he hp hrn ht hc
    have hqY : Y < q := by
      by_cases hh : q ≤ Y
      · exact False.elim (hn (hw q hq hh))
      · omega
    omega
  · have hle := owner_residue_le h hp (by omega)
    omega

/-- A root is either a prompt positive acquisition or a first hit
blocked already by the anchor. The second alternative cannot be
dropped: eligibility is not inherited under residue descent. -/
def ResidueRoot (n : Nat) (tau : Nat → Nat) (p : Nat) : Prop :=
  Prime p ∧ 0 < residue n p ∧
    (tau p = residue n p ∨ ¬ Nat.Coprime (n-residue n p) n)

inductive ResiduePath (n : Nat) (tau : Nat → Nat) : Nat → Nat → Nat → Prop where
  | root {p : Nat} (hp : ResidueRoot n tau p) : ResiduePath n tau p p 0
  | step {p q r k : Nat}
      (hp : Prime p) (hq : Prime q) (hlt : q < p)
      (hpos : 0 < residue n q)
      (hstride : tau q + 2*q ≤ residue n p)
      (hcontract : 3*residue n q < residue n p)
      (tail : ResiduePath n tau q r k) : ResiduePath n tau p r (k+1)

/-- Every prime not reserved by the anchor has a finite contraction
path terminating at one of the two explicitly distinguished roots. -/
theorem residue_path_exists {n p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (he : 2 ∣ n) (hp : Prime p)
    (hrn : residue n p < n) (hn : ¬ p ∣ n) :
    ∃ r k, ResiduePath n tau p r k := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    have hpos : 0 < residue n p := by
      unfold residue
      by_cases hm : n % p = 0
      · exact False.elim (hn (Nat.dvd_of_mod_eq_zero hm))
      · omega
    by_cases hc : Nat.Coprime (n-residue n p) n
    · by_cases ht : residue n p < tau p
      · obtain ⟨q,hq,hqp,hqn,hqpos,hqo,hs,hcontract⟩ :=
          first_hit_contraction h he hp hrn ht hc
        obtain ⟨r,k,hpath⟩ := ih q hqp hq (by omega) hqn
        exact ⟨r,k+1,.step hp hq hqp hqpos hs hcontract hpath⟩
      · have hle := owner_residue_le h hp (by omega)
        exact ⟨p,0,.root ⟨hp,hpos,Or.inl (by omega)⟩⟩
    · exact ⟨p,0,.root ⟨hp,hpos,Or.inr hc⟩⟩

theorem path_root {n p r k : Nat} {tau : Nat → Nat}
    (h : ResiduePath n tau p r k) : ResidueRoot n tau r := by
  induction h with
  | root hr => exact hr
  | step _ _ _ _ _ _ _ ih => exact ih

theorem path_geometric {n p r k : Nat} {tau : Nat → Nat}
    (h : ResiduePath n tau p r k) :
    3^k * residue n r ≤ residue n p := by
  induction h with
  | root => simp
  | step _ _ _ _ _ hc _ ih =>
    rw [Nat.pow_succ, Nat.mul_comm (3^_) 3,Nat.mul_assoc]
    have hh := Nat.mul_le_mul_left 3 ih
    omega

/-- Every step is paid by a distinct actual positive owner time.
Even if the terminal root has an anchor-blocked first hit, its
owner occurs before the preceding first-hit residue. -/
theorem path_owner_times {n p r k : Nat} {tau : Nat → Nat}
    (ledger : Ledger n tau) (h : ResiduePath n tau p r k)
    (hrn : residue n p < n) :
    ∃ ds : List Nat, ds.length = k ∧
      ds.Pairwise (fun a b => b < a) ∧
      ∀ d ∈ ds, 0 < d ∧ d < residue n p ∧
        ∃ q, Prime q ∧ tau q = d := by
  induction h with
  | root hr => exact ⟨[],rfl,by simp,by simp⟩
  | step hp hq hlt hpos hs hc tail ih =>
    rename_i p q r k
    obtain ⟨ds,hlen,hpair,hds⟩ := ih (by omega)
    have hprime := residue_lt_prime (n := n) hq
    have howner : residue n q ≤ tau q :=
      owner_residue_le ledger hq (by omega)
    refine ⟨tau q::ds,by simp [hlen],List.pairwise_cons.mpr ⟨?_,hpair⟩,?_⟩
    · intro d hd
      have hh := (hds d hd).2.1
      omega
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | ht
      · exact ⟨by omega,by omega,q,hq,rfl⟩
      · obtain ⟨hd0,hdq,hlabel⟩ := hds d ht
        exact ⟨hd0,by omega,hlabel⟩

/-- Actual reciprocal-cost support, rather than a count of prime labels.
The path's owner times are paid at most once. This is a single-path
certificate; different paths may reuse the same owners. -/
theorem path_support_certificate {n p r k : Nat} {tau : Nat → Nat}
    (ledger : Ledger n tau) (h : ResiduePath n tau p r k)
    (hrn : residue n p < n) :
    ∃ ds : List Nat, ds.length = k ∧ ds.Nodup ∧
      (∀ d ∈ ds, d ∈ costSupport n tau ∧ d < residue n p) := by
  classical
  obtain ⟨ds,hlen,hpair,hds⟩ := path_owner_times ledger h hrn
  refine ⟨ds,hlen,?_,?_⟩
  · exact hpair.imp (fun hlt => by omega)
  · intro d hd
    obtain ⟨h0,hlt,q,hq,howner⟩ := hds d hd
    refine ⟨?_,hlt⟩
    unfold costSupport
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega),?_⟩
    exact decide_eq_true ⟨h0,Or.inr ⟨q,hq,howner⟩⟩

#print axioms path_support_certificate
#print axioms path_owner_times
#print axioms first_hit_contraction
#print axioms early_first_hit_prompt
#print axioms residue_path_exists
#print axioms path_root
#print axioms path_geometric
end Erdos460.Acquisition
