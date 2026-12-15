import OwnerProfile

/-! Actual owner bundles with unequal cofactor slots.
The product is charged once per represented signed slot difference.
All rows, labels and owners belong to the same strict anchored ledger. -/
namespace Erdos460.PuncturedOwnerProfile
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerProfile

def absGap (a b : Nat) : Nat := a-b+(b-a)
def rowGap (n b p i : Nat) : Nat := hit n p i-b
def determinant (n b p r i j : Nat) : Nat :=
  absGap (p*rowGap n b r j) (r*rowGap n b p i)

theorem absGap_zero {a b : Nat} : absGap a b = 0 ↔ a = b := by
  unfold absGap
  omega

theorem absGap_dvd {q a b : Nat} (ha : q ∣ a) (hb : q ∣ b) :
    q ∣ absGap a b :=
  Nat.dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)

theorem absGap_lt {a b C : Nat} (ha : a < C) (hb : b < C) :
    absGap a b < C := by
  unfold absGap
  omega

theorem absGap_eq_of_balance {a b c d : Nat} (h : a+d=c+b) :
    absGap a b = absGap c d := by
  unfold absGap
  omega

theorem hit_lt_window {n p i J : Nat} (hp : 0 < p) (hi : i < J) :
    hit n p i < J*p := by
  have hr := Nat.mod_lt n hp
  have hm := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at hm
  unfold hit
  omega

theorem hit_lt_endpoint {n p i : Nat} (hp : 0 < p) (hi : i < n/p) :
    hit n p i < n := by
  have hm := Nat.mul_lt_mul_of_pos_right hi hp
  have he := Nat.div_add_mod n p
  rw [Nat.mul_comm p (n/p)] at he
  unfold hit
  omega

theorem label_dvd_gap {n b p q i : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : b < n) (hq : Prime q) (ho : tau q = b)
    (hp : 0 < p) (hi : i < n/p) (hbi : b ≤ hit n p i)
    (hqc : q ∣ cofactor n p i) : q ∣ rowGap n b p i := by
  have hqn := h.incidence q hq (by omega : tau q < n)
  rw [ho] at hqn
  have hqd : q ∣ n-hit n p i := by
    rw [hit_factor hi]
    exact Nat.dvd_mul_left_of_dvd hqc p
  have hd := Nat.dvd_sub hqn hqd
  have hn := hit_lt_endpoint hp hi
  have he : n-b-(n-hit n p i) = hit n p i-b := by omega
  rwa [he] at hd

theorem target_not_dvd_gap {n b p i : Nat}
    (hp : 0 < p) (hi : i < n/p) (hbi : b ≤ hit n p i)
    (hfree : ¬ p ∣ n-b) : ¬ p ∣ rowGap n b p i := by
  intro hd
  have hpd : p ∣ n-hit n p i := by
    rw [hit_factor hi]
    exact Nat.dvd_mul_right _ _
  have hs := Nat.dvd_add hpd hd
  have hn := hit_lt_endpoint hp hi
  have he : n-hit n p i+rowGap n b p i = n-b := by
    unfold rowGap
    omega
  rw [he] at hs
  exact hfree hs

theorem determinant_ne_zero {n b p r i j : Nat}
    (hp : Prime p) (hr : Prime r) (hne : p ≠ r)
    (hi : i < n/p) (hbi : b ≤ hit n p i) (hfree : ¬ p ∣ n-b) :
    determinant n b p r i j ≠ 0 := by
  intro hz
  have he := absGap_zero.mp hz
  have hd : p ∣ r*rowGap n b p i := by
    rw [← he]
    exact Nat.dvd_mul_right _ _
  have hg := (prime_coprime_distinct hp hr hne).dvd_of_dvd_mul_left hd
  exact target_not_dvd_gap (by have := hp.1; omega) hi hbi hfree hg

/-- Chronology removes the owner-height term from the determinant bound. -/
theorem determinant_lt {n b p r i j J : Nat}
    (hp : 0 < p) (hr : 0 < r) (hi : i < J) (hj : j < J) :
    determinant n b p r i j < J*p*r := by
  have hgp : rowGap n b p i < J*p := by
    have hh := hit_lt_window (n:=n) hp hi
    unfold rowGap
    omega
  have hgr : rowGap n b r j < J*r := by
    have hh := hit_lt_window (n:=n) hr hj
    unfold rowGap
    omega
  have ha := Nat.mul_lt_mul_of_pos_left hgr hp
  have hb := Nat.mul_lt_mul_of_pos_left hgp hr
  have ea : p*(J*r) = J*p*r := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have eb : r*(J*p) = J*p*r := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [ea] at ha
  rw [eb] at hb
  exact absGap_lt ha hb

/-- The signed difference is encoded without integer subtraction. -/
theorem determinant_eq_of_shift {n b p r i j i₀ j₀ : Nat}
    (hi : b ≤ hit n p i) (hj : b ≤ hit n r j)
    (hi₀ : b ≤ hit n p i₀) (hj₀ : b ≤ hit n r j₀)
    (hshift : i+j₀=i₀+j) :
    determinant n b p r i j = determinant n b p r i₀ j₀ := by
  have e1 : rowGap n b p i+b = n%p+i*p := Nat.sub_add_cancel hi
  have e2 : rowGap n b r j+b = n%r+j*r := Nat.sub_add_cancel hj
  have e3 : rowGap n b p i₀+b = n%p+i₀*p := Nat.sub_add_cancel hi₀
  have e4 : rowGap n b r j₀+b = n%r+j₀*r := Nat.sub_add_cancel hj₀
  have f1 := congrArg (fun z : Nat => r*z) e1
  have f2 := congrArg (fun z : Nat => p*z) e2
  have f3 := congrArg (fun z : Nat => r*z) e3
  have f4 := congrArg (fun z : Nat => p*z) e4
  have fs := congrArg (fun z : Nat => p*r*z) hshift
  simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm] at f1 f2 f3 f4 fs
  unfold determinant
  apply absGap_eq_of_balance
  omega

/-- A label in any translated slot profile divides the representative determinant. -/
theorem label_dvd_determinant {n b p r q i j i₀ j₀ : Nat}
    {tau : Nat → Nat} (h : Ledger n tau) (hb : b < n)
    (hp : 0 < p) (hr : 0 < r) (hq : Prime q) (ho : tau q = b)
    (hi : i < n/p) (hj : j < n/r)
    (hbi : b ≤ hit n p i) (hbj : b ≤ hit n r j)
    (hbi₀ : b ≤ hit n p i₀) (hbj₀ : b ≤ hit n r j₀)
    (hqp : q ∣ cofactor n p i) (hqr : q ∣ cofactor n r j)
    (hshift : i+j₀=i₀+j) : q ∣ determinant n b p r i₀ j₀ := by
  have hgp := label_dvd_gap h hb hq ho hp hi hbi hqp
  have hgr := label_dvd_gap h hb hq ho hr hj hbj hqr
  have hd : q ∣ determinant n b p r i j :=
    absGap_dvd (Nat.dvd_mul_left_of_dvd hgr p) (Nat.dvd_mul_left_of_dvd hgp r)
  rwa [determinant_eq_of_shift hbi hbj hbi₀ hbj₀ hshift] at hd

/-- Distinct labels, all at one owner and one signed slot difference. -/
theorem shifted_class_product_dvd {n b p r i₀ j₀ : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p) (hr : Prime r)
    (hbi₀ : b ≤ hit n p i₀) (hbj₀ : b ≤ hit n r j₀)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (ip jr : Nat → Nat)
    (hslots : ∀ q ∈ qs, ip q < n/p ∧ jr q < n/r ∧
      b ≤ hit n p (ip q) ∧ b ≤ hit n r (jr q) ∧
      q ∣ cofactor n p (ip q) ∧ q ∣ cofactor n r (jr q) ∧
      ip q+j₀=i₀+jr q) :
    qs.prod ∣ determinant n b p r i₀ j₀ := by
  apply prime_product_dvd qs hn hprime
  intro q hq
  obtain ⟨hi,hj,hbi,hbj,hqp,hqr,hshift⟩ := hslots q hq
  exact label_dvd_determinant h hb.1 (by have := hp.1; omega)
    (by have := hr.1; omega) (hprime q hq) (howner q hq)
    hi hj hbi hbj hbi₀ hbj₀ hqp hqr hshift

theorem shifted_class_product_lt {n b p r i₀ j₀ J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p) (hr : Prime r)
    (hne : p ≠ r) (hlate : b < tau p)
    (hi₀ : i₀ < n/p) (hbi₀ : b ≤ hit n p i₀) (hbj₀ : b ≤ hit n r j₀)
    (hiJ : i₀ < J) (hjJ : j₀ < J)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (ip jr : Nat → Nat)
    (hslots : ∀ q ∈ qs, ip q < n/p ∧ jr q < n/r ∧
      b ≤ hit n p (ip q) ∧ b ≤ hit n r (jr q) ∧
      q ∣ cofactor n p (ip q) ∧ q ∣ cofactor n r (jr q) ∧
      ip q+j₀=i₀+jr q) :
    qs.prod < J*p*r := by
  have hd := shifted_class_product_dvd h hb hp hr hbi₀ hbj₀ qs hn hprime howner ip jr hslots
  have hz := determinant_ne_zero (j:=j₀) hp hr hne hi₀ hbi₀ (late_not_owner_dvd h hb hp hlate)
  exact Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd)
    (determinant_lt (by have := hp.1; omega) (by have := hr.1; omega) hiJ hjJ)

/-- A representative uses actual strict rows, at or after the common owner. -/
def LegalPair (n b p r : Nat) (s : Nat × Nat) : Prop :=
  s.1 < n/p ∧ s.2 < n/r ∧ b ≤ hit n p s.1 ∧ b ≤ hit n r s.2

/-- Each label is assigned to one represented signed-difference class.
No disjointness of all available classes is assumed. -/
def ClassCover (n b p r : Nat) (qs : List Nat) (reps : List (Nat × Nat)) : Prop :=
  ∀ q ∈ qs, ∃ s ∈ reps, ∃ i j,
    LegalPair n b p r (i,j) ∧ q ∣ cofactor n p i ∧
      q ∣ cofactor n r j ∧ i+s.2=s.1+j

theorem dvd_product_of_member {q d : Nat} :
    ∀ ds : List Nat, d ∈ ds → q ∣ d → q ∣ ds.prod
  | [], h, _ => by simp at h
  | a::ds,hm,hd => by
    simp only [List.mem_cons] at hm
    simp only [List.prod_cons]
    rcases hm with he | ht
    · subst d
      exact Nat.dvd_trans hd (Nat.dvd_mul_right a ds.prod)
    · exact Nat.dvd_trans (dvd_product_of_member ds ht hd) (Nat.dvd_mul_left ds.prod a)

theorem product_cover (qs ds : List Nat) (hn : qs.Nodup)
    (hp : ∀ q ∈ qs, Prime q)
    (hc : ∀ q ∈ qs, ∃ d ∈ ds, q ∣ d) : qs.prod ∣ ds.prod := by
  apply prime_product_dvd qs hn hp
  intro q hq
  obtain ⟨d,hd,hqd⟩ := hc q hq
  exact dvd_product_of_member ds hd hqd

/-- Exact product certificate over the represented differences. -/
theorem class_cover_product_dvd {n b p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p) (hr : Prime r)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (reps : List (Nat × Nat))
    (hrep : ∀ s ∈ reps, LegalPair n b p r s)
    (hc : ClassCover n b p r qs reps) :
    qs.prod ∣ (reps.map (fun s => determinant n b p r s.1 s.2)).prod := by
  apply product_cover qs _ hn hprime
  intro q hq
  obtain ⟨s,hs,i,j,hij,hqp,hqr,hshift⟩ := hc q hq
  obtain ⟨_,_,hbsi,hbsj⟩ := hrep s hs
  refine ⟨determinant n b p r s.1 s.2, List.mem_map.mpr ⟨s,hs,rfl⟩,?_⟩
  exact label_dvd_determinant h hb.1 (by have := hp.1; omega)
    (by have := hr.1; omega) (hprime q hq) (howner q hq)
    hij.1 hij.2.1 hij.2.2.1 hij.2.2.2 hbsi hbsj hqp hqr hshift

theorem product_positive :
    ∀ ds : List Nat, (∀ d ∈ ds, 0 < d) → 0 < ds.prod
  | [], _ => by simp
  | d::ds,h => by
    simpa only [List.prod_cons] using Nat.mul_pos (h d (by simp))
      (product_positive ds (fun e he => h e (by simp [he])))

theorem product_cap (B : Nat) :
    ∀ ds : List Nat, (∀ d ∈ ds, d ≤ B) → ds.prod ≤ B^ds.length
  | [], _ => by simp
  | d::ds,h => by
    have ht := product_cap B ds (fun e he => h e (by simp [he]))
    have hh := h d (by simp)
    simpa only [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm] using
      Nat.mul_le_mul hh ht

theorem product_strict_cap {B : Nat} (hB : 0 < B) (ds : List Nat)
    (hne : ds ≠ []) (h : ∀ d ∈ ds, d < B) : ds.prod < B^ds.length := by
  cases ds with
  | nil => exact False.elim (hne rfl)
  | cons d ds =>
    have ht := product_cap B ds (fun e he => Nat.le_of_lt (h e (by simp [he])))
    have hh := h d (by simp)
    have hp : 0 < B^ds.length := Nat.pow_pos hB
    have h1 := Nat.mul_le_mul_left d ht
    have h2 := Nat.mul_lt_mul_of_pos_right hh hp
    simpa only [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm] using
      Nat.lt_of_le_of_lt h1 h2

theorem pow_mono_exponent {B i j : Nat} (hB : 0 < B) (hij : i ≤ j) :
    B^i ≤ B^j := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    simp [hi]
  | succ j ih =>
    by_cases hj : i ≤ j
    · have hstep := Nat.mul_le_mul_left (B^j) (show 1 ≤ B by omega)
      have he : B^j ≤ B^(j+1) := by simpa only [Nat.mul_one,Nat.pow_succ] using hstep
      exact Nat.le_trans (ih hj) he
    · have hi : i=j+1 := by omega
      simp [hi]

/-- Sparse class bound. The exponent is the supplied cover length,
not the size of the full possible signed-difference interval. -/
theorem class_cover_product_lt {n b p r J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p) (hr : Prime r)
    (hne : p ≠ r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (reps : List (Nat × Nat)) (hrne : reps ≠ [])
    (hrep : ∀ s ∈ reps, LegalPair n b p r s)
    (hJ : ∀ s ∈ reps, s.1 < J ∧ s.2 < J)
    (hc : ClassCover n b p r qs reps) :
    qs.prod < (J*p*r)^reps.length := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hr0 : 0 < r := by have := hr.1; omega
  have hJ0 : 0 < J := by
    cases reps with
    | nil => exact False.elim (hrne rfl)
    | cons s ss => have ht := hJ s (by simp); omega
  have hB : 0 < J*p*r := Nat.mul_pos (Nat.mul_pos hJ0 hp0) hr0
  let ds := reps.map (fun s => determinant n b p r s.1 s.2)
  have hpos : ∀ d ∈ ds, 0 < d := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hd
    have hs' := hrep s hs
    exact Nat.pos_of_ne_zero (determinant_ne_zero hp hr hne hs'.1 hs'.2.2.1
      (late_not_owner_dvd h hb hp hlate))
  have hbound : ∀ d ∈ ds, d < J*p*r := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hd
    exact determinant_lt hp0 hr0 (hJ s hs).1 (hJ s hs).2
  have hdne : ds ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp only [ds,List.length_map,List.length_nil] at hl
    exact hrne (List.length_eq_zero_iff.mp hl)
  have hdvd := class_cover_product_dvd h hb hp hr qs hn hprime howner reps hrep hc
  have hle := Nat.le_of_dvd (product_positive ds hpos) hdvd
  have hlt := product_strict_cap hB ds hdne hbound
  simpa only [ds,List.length_map] using Nat.lt_of_le_of_lt hle hlt

theorem cover_length_gt {n b p r J s : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p) (hr : Prime r)
    (hne : p ≠ r) (hlate : b < tau p) (hJ0 : 0 < J)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (reps : List (Nat × Nat)) (hrne : reps ≠ [])
    (hrep : ∀ a ∈ reps, LegalPair n b p r a)
    (hJ : ∀ a ∈ reps, a.1 < J ∧ a.2 < J)
    (hc : ClassCover n b p r qs reps) (hmass : (J*p*r)^s ≤ qs.prod) :
    s < reps.length := by
  have hlt := class_cover_product_lt h hb hp hr hne hlate qs hn hprime howner
    reps hrne hrep hJ hc
  have hB : 0 < J*p*r := Nat.mul_pos (Nat.mul_pos hJ0 (by have := hp.1; omega))
    (by have := hr.1; omega)
  by_cases hlen : reps.length ≤ s
  · have hpow := pow_mono_exponent hB hlen
    omega
  · omega

/-- Removing labels costs one additional difference class per removed label.
The retained profiles may differ by one common additive translation. -/
theorem punctured_profile_product_lt {n b p r J q₀ : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p) (hr : Prime r)
    (hne : p ≠ r) (hlate : b < tau p)
    (keep drop : List Nat) (hq₀ : q₀ ∈ keep) (hn : (keep++drop).Nodup)
    (hprime : ∀ q ∈ keep++drop, Prime q)
    (howner : ∀ q ∈ keep++drop, tau q = b)
    (ip jr : Nat → Nat)
    (hslots : ∀ q ∈ keep++drop, LegalPair n b p r (ip q,jr q) ∧
      ip q < J ∧ jr q < J ∧ q ∣ cofactor n p (ip q) ∧ q ∣ cofactor n r (jr q))
    (hshift : ∀ q ∈ keep, ip q+jr q₀=ip q₀+jr q) :
    (keep++drop).prod < (J*p*r)^(drop.length+1) := by
  let reps := (ip q₀,jr q₀)::drop.map (fun q => (ip q,jr q))
  have hq₀all : q₀ ∈ keep++drop := List.mem_append_left _ hq₀
  have hs₀ := hslots q₀ hq₀all
  have hrep : ∀ s ∈ reps, LegalPair n b p r s := by
    intro s hs
    rcases List.mem_cons.mp hs with he | he
    · subst s
      exact hs₀.1
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
      exact (hslots q (List.mem_append_right _ hq)).1
  have hJ : ∀ s ∈ reps, s.1 < J ∧ s.2 < J := by
    intro s hs
    rcases List.mem_cons.mp hs with he | he
    · subst s
      exact ⟨hs₀.2.1,hs₀.2.2.1⟩
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
      have ht := hslots q (List.mem_append_right _ hq)
      exact ⟨ht.2.1,ht.2.2.1⟩
  have hc : ClassCover n b p r (keep++drop) reps := by
    intro q hq
    have ht := hslots q hq
    rcases List.mem_append.mp hq with hk | hd
    · exact ⟨(ip q₀,jr q₀),by simp [reps],ip q,jr q,
        ht.1,ht.2.2.2.1,ht.2.2.2.2,hshift q hk⟩
    · refine ⟨(ip q,jr q),?_,ip q,jr q,ht.1,ht.2.2.2.1,ht.2.2.2.2,rfl⟩
      simp only [reps,List.mem_cons]
      exact Or.inr (List.mem_map.mpr ⟨q,hd,rfl⟩)
  have ht := class_cover_product_lt h hb hp hr hne hlate (keep++drop) hn
    hprime howner reps (by simp [reps]) hrep hJ hc
  simpa only [reps,List.length_cons,List.length_map] using ht

theorem normalized_profiles_differ {n b p r J q₀ u v : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p) (hr : Prime r)
    (hne : p ≠ r) (hlate : b < tau p)
    (keep drop : List Nat) (hq₀ : q₀ ∈ keep) (hn : (keep++drop).Nodup)
    (hprime : ∀ q ∈ keep++drop, Prime q)
    (howner : ∀ q ∈ keep++drop, tau q = b)
    (ip jr : Nat → Nat)
    (hslots : ∀ q ∈ keep++drop, LegalPair n b p r (ip q,jr q) ∧
      ip q < J ∧ jr q < J ∧ q ∣ cofactor n p (ip q) ∧ q ∣ cofactor n r (jr q))
    (huv : ∀ q ∈ keep, u ≤ ip q ∧ v ≤ jr q)
    (hmass : (J*p*r)^(drop.length+1) ≤ (keep++drop).prod) :
    ∃ q ∈ keep, ip q-u ≠ jr q-v := by
  classical
  by_cases he : ∃ q ∈ keep, ip q-u ≠ jr q-v
  · exact he
  · have hall : ∀ q ∈ keep, ip q-u = jr q-v := by
      intro q hq
      by_cases hh : ip q-u = jr q-v
      · exact hh
      · exact False.elim (he ⟨q,hq,hh⟩)
    have hshift : ∀ q ∈ keep, ip q+jr q₀=ip q₀+jr q := by
      intro q hq
      have h1 := hall q hq
      have h2 := hall q₀ hq₀
      have h3 := huv q hq
      have h4 := huv q₀ hq₀
      omega
    have hlt := punctured_profile_product_lt h hb hp hr hne hlate keep drop hq₀ hn
      hprime howner ip jr hslots hshift
    omega

/-- Arithmetic data for the genuine-history regression checked separately. -/
theorem shifted_budget_boundary :
    ([2,3,5,7,11] : List Nat).prod = 2310 ∧
    4*13*17 = 884 ∧ 884 < 2310 ∧
    determinant 2311 1 13 17 1 1 = 42 ∧
    determinant 2311 1 13 17 2 0 = 400 ∧
    determinant 2311 1 13 17 1 3 = 484 ∧
    2310 ∣ 42*400*484 := by decide

#print axioms label_dvd_gap
#print axioms target_not_dvd_gap
#print axioms determinant_ne_zero
#print axioms determinant_lt
#print axioms determinant_eq_of_shift
#print axioms label_dvd_determinant
#print axioms shifted_class_product_dvd
#print axioms shifted_class_product_lt
#print axioms product_cover
#print axioms class_cover_product_dvd
#print axioms class_cover_product_lt
#print axioms cover_length_gt
#print axioms punctured_profile_product_lt
#print axioms normalized_profiles_differ
#print axioms shifted_budget_boundary

/-
BLOCKED: the unconditional #460 step remains the same-endpoint weighted
Hall estimate from #170/#186. For every sequence n_j tending to infinity with FULL
strict anchored reciprocal cost W(n_j) <= C, prove delta(n_j)=o(log n_j),
where delta is the maximum over subsets A of the actual legal rough rows
of sum_{r in A} w_r - sum_{b in N(A)} log(n)/(sqrt(log log(n))*b).
N(A) must be the complete actual chronological owner neighborhood at n.
The finite profile separation above supplies no such uniform estimate;
varying bundles and heavy reuse of one label remain unbounded here.
-/

end Erdos460.PuncturedOwnerProfile
