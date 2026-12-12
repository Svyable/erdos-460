import Lean

namespace Erdos460.AllInputDeadline

/-! Prime, prime_factor, common_prime and not_coprime are reused
from f618b07 (research/middle-delay/Delay.lean), with the namespace changed. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem prime_factor (m : Nat) (hm : 1 < m) :
    ∃ p, Prime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : Prime m
    · exact ⟨m,h,Nat.dvd_refl m⟩
    · have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        classical
        by_cases hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m
        · exact hex
        · exfalso
          apply h
          refine ⟨by omega, fun d hd => ?_⟩
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = m
            · exact Or.inr h2
            · exact False.elim (hex ⟨d,hd,h1,h2⟩)
      obtain ⟨d,hd,h1,h2⟩ := hex
      have hle := Nat.le_of_dvd (by omega : 0 < m) hd
      have hd0 : d ≠ 0 := by
        intro h0
        subst d
        simp at hd
        omega
      obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpd hd⟩

theorem common_prime {m k : Nat} (hm : 0 < m)
    (h : ¬ Nat.Coprime m k) : ∃ p, Prime p ∧ p ∣ m ∧ p ∣ k := by
  have hpos := Nat.gcd_pos_of_pos_left k hm
  have hg : 1 < Nat.gcd m k := by
    unfold Nat.Coprime at h
    omega
  obtain ⟨p,hp,hd⟩ := prime_factor _ hg
  exact ⟨p,hp,Nat.dvd_trans hd (Nat.gcd_dvd_left _ _),
    Nat.dvd_trans hd (Nat.gcd_dvd_right _ _)⟩

theorem not_coprime {m k p : Nat} (hp : Prime p)
    (hm : p ∣ m) (hk : p ∣ k) : ¬ Nat.Coprime m k := by
  intro hc
  have hg := Nat.dvd_gcd hm hk
  rw [hc.gcd_eq_one,Nat.dvd_one] at hg
  have := hp.1
  omega

/-- Strict finite offset scan, with the zero anchor. -/
def Scan (n : Nat) (B : Nat → Prop) : Prop :=
  (∀ a, B a → 0 < a ∧ a < n) ∧
  ∀ d, 0 < d → d < n →
    (B d ↔ Nat.Coprime (n-d) n ∧
      ∀ b, B b → b < d → Nat.Coprime (n-d) (n-b))

def Eligible (n d : Nat) : Prop :=
  0 < d ∧ d < n ∧ Nat.Coprime (n-d) n

/-- Can this prime occur at any earlier anchor-eligible offset?
No acceptance bits appear. -/
def Potential (n d p : Nat) : Prop :=
  Prime p ∧ p ∣ n-d ∧
    ∃ e, Eligible n e ∧ e < d ∧ p ∣ n-e

def Acquired (n : Nat) (B : Nat → Prop) (p t : Nat) : Prop :=
  ∃ b, B b ∧ b ≤ t ∧ p ∣ n-b

def FirstDeadline (n p t : Nat) : Prop :=
  Eligible n t ∧ Prime p ∧ p ∣ n-t ∧
    ((∀ q, ¬ Potential n t q) ∨
      (∀ q, Potential n t q → q = p))

def CertifiedBlocked (n d : Nat) : Prop :=
  ∃ p t, FirstDeadline n p t ∧ t < d ∧ p ∣ n-d

theorem selected_eligible {n : Nat} {B : Nat → Prop}
    (h : Scan n B) {d : Nat} (hd : B d) : Eligible n d :=
  ⟨(h.1 d hd).1, (h.1 d hd).2,
    ((h.2 d (h.1 d hd).1 (h.1 d hd).2).mp hd).1⟩

theorem actual_rejection_witness {n d : Nat} {B : Nat → Prop}
    (h : Scan n B) (hel : Eligible n d) (hr : ¬ B d) :
    ∃ p b, Potential n d p ∧ B b ∧ b < d ∧ p ∣ n-b := by
  classical
  have hb : ∃ b, B b ∧ b < d ∧ ¬ Nat.Coprime (n-d) (n-b) := by
    by_cases hn : ∃ b, B b ∧ b < d ∧ ¬ Nat.Coprime (n-d) (n-b)
    · exact hn
    · exfalso
      apply hr
      apply (h.2 d hel.1 hel.2.1).mpr
      refine ⟨hel.2.2, ?_⟩
      intro b hB hlt
      by_cases hc : Nat.Coprime (n-d) (n-b)
      · exact hc
      · exact False.elim (hn ⟨b,hB,hlt,hc⟩)
  obtain ⟨b,hB,hlt,hc⟩ := hb
  obtain ⟨p,hp,hpd,hpb⟩ := common_prime (by have := hel.2.1; omega) hc
  exact ⟨p,b,⟨hp,hpd,b,selected_eligible h hB,hlt,hpb⟩,hB,hlt,hpb⟩

/-- Empty potential-blocker list gives an actual acceptance. -/
theorem forced_accept {n d : Nat} {B : Nat → Prop}
    (h : Scan n B) (hel : Eligible n d)
    (he : ∀ q, ¬ Potential n d q) : B d := by
  classical
  by_cases hr : B d
  · exact hr
  · obtain ⟨p,_,hp,_,_,_⟩ := actual_rejection_witness h hel hr
    exact False.elim (he p hp)

/-- Both kinds of history-free deadline are sound for the actual scan. -/
theorem deadline_sound {n p t : Nat} {B : Nat → Prop}
    (h : Scan n B) (hd : FirstDeadline n p t) : Acquired n B p t := by
  classical
  rcases hd with ⟨hel,hp,hpt,hcase⟩
  rcases hcase with he | hu
  · exact ⟨t,forced_accept h hel he,Nat.le_refl _,hpt⟩
  · by_cases ha : B t
    · exact ⟨t,ha,Nat.le_refl _,hpt⟩
    · obtain ⟨q,b,hq,hB,hlt,hqb⟩ := actual_rejection_witness h hel ha
      have hqp := hu q hq
      subst q
      exact ⟨b,hB,by omega,hqb⟩

/-- A certified earlier acquisition eliminates a later mark. -/
theorem certified_blocked_rejects {n d : Nat} {B : Nat → Prop}
    (h : Scan n B) (hc : CertifiedBlocked n d) : ¬ B d := by
  intro hB
  obtain ⟨p,t,ht,htd,hpd⟩ := hc
  obtain ⟨b,hb,hbt,hpb⟩ := deadline_sound h ht
  have hlt : b < d := by omega
  have hcop := ((h.2 d (h.1 d hB).1 (h.1 d hB).2).mp hB).2 b hb hlt
  exact not_coprime ht.2.1 hpd hpb hcop

/-- Lower and upper history-free envelopes for all anchored inputs. -/
theorem envelope_sandwich {n d : Nat} {B : Nat → Prop} (h : Scan n B) :
    (Eligible n d ∧ (∀ q, ¬ Potential n d q) → B d) ∧
    (B d → Eligible n d ∧ ¬ CertifiedBlocked n d) :=
  ⟨fun hd => forced_accept h hd.1 hd.2,
   fun hb => ⟨selected_eligible h hb, fun hc => certified_blocked_rejects h hc hb⟩⟩

/-- The unique candidate prime of a rejected mark is forced, not a
choice of witness. -/
theorem private_after_deadline {n d p t : Nat} {B : Nat → Prop}
    (h : Scan n B) (ht : FirstDeadline n p t)
    (hlt : t < d) (hpd : p ∣ n-d) :
    ¬ B d ∧ ∃ b, B b ∧ b < d ∧ p ∣ n-b := by
  have hr := certified_blocked_rejects h ⟨p,t,ht,hlt,hpd⟩
  obtain ⟨b,hB,hbt,hpb⟩ := deadline_sound h ht
  exact ⟨hr,b,hB,by omega,hpb⟩

/-- Any earlier blocker in an eligible mark belongs to the potential set. -/
theorem private_witness_unique {n d p q b : Nat} {B : Nat → Prop}
    (h : Scan n B) (hu : ∀ r, Potential n d r → r = p)
    (hq : Prime q) (hqd : q ∣ n-d) (hqb : q ∣ n-b)
    (hb : B b) (hlt : b < d) : q = p :=
  hu q ⟨hq,hqd,b,selected_eligible h hb,hlt,hqb⟩

/-- The exact bounded prime witness for every rejection, including the anchor.
The bound p≤d is needed by the simultaneous-prefix cover; no prime larger
than the current prefix can explain a rejection. -/
theorem full_rejection_witness {n d : Nat} {B : Nat → Prop}
    (h : Scan n B) (hd0 : 0 < d) (hdn : d < n) (hr : ¬ B d) :
    ∃ p, Prime p ∧ p ≤ d ∧ p ∣ n-d ∧
      (p ∣ n ∨ ∃ b, B b ∧ b < d ∧ p ∣ n-b) := by
  classical
  by_cases ha : Nat.Coprime (n-d) n
  · obtain ⟨p,b,hp,hB,hlt,hpb⟩ :=
      actual_rejection_witness h ⟨hd0,hdn,ha⟩ hr
    have hdvd : p ∣ d-b := by
      have he : (n-b)-(n-d) = d-b := by omega
      rw [← he]
      exact Nat.dvd_sub hpb hp.2.1
    have hle := Nat.le_of_dvd (by omega : 0 < d-b) hdvd
    exact ⟨p,hp.1,by omega,hp.2.1,Or.inr ⟨b,hB,hlt,hpb⟩⟩
  · obtain ⟨p,hp,hpd,hpn⟩ := common_prime (by omega : 0 < n-d) ha
    have hdvd : p ∣ d := by
      have he : n-(n-d) = d := by omega
      rw [← he]
      exact Nat.dvd_sub hpn hpd
    exact ⟨p,hp,Nat.le_of_dvd hd0 hdvd,hpd,Or.inl hpn⟩

/-- Every positive-owned prime has a unique actual owner. -/
theorem owner_unique {n p a b : Nat} {B : Nat → Prop}
    (h : Scan n B) (hp : Prime p) (ha : B a) (hb : B b)
    (hpa : p ∣ n-a) (hpb : p ∣ n-b) : a = b := by
  by_cases he : a = b
  · exact he
  · by_cases hlt : a < b
    · have hc := ((h.2 b (h.1 b hb).1 (h.1 b hb).2).mp hb).2 a ha hlt
      exact False.elim (not_coprime hp hpb hpa hc)
    · have hgt : b < a := by omega
      have hc := ((h.2 a (h.1 a ha).1 (h.1 a ha).2).mp ha).2 b hb hgt
      exact False.elim (not_coprime hp hpa hpb hc)

/-- All paid prime uses in a prefix are therefore bounded by the prefix
endpoint. This is the finite causal transport, not a sieve estimate. -/
theorem prefix_witnesses {n D : Nat} {B : Nat → Prop}
    (h : Scan n B) (hD : D < n) :
    ∀ d, 0 < d → d ≤ D → ¬ B d →
      ∃ p, Prime p ∧ p ≤ d ∧ p ≤ D ∧ p ∣ n-d ∧
        (p ∣ n ∨ ∃ b, B b ∧ b < d ∧ p ∣ n-b) := by
  intro d hd hdD hn
  obtain ⟨p,hp,hpd,hdiv,hw⟩ := full_rejection_witness h hd (by omega) hn
  exact ⟨p,hp,hpd,by omega,hdiv,hw⟩

/-- The other convention, with no zero anchor and the same strict cutoff. -/
def UnanchoredScan (n : Nat) (U : Nat → Prop) : Prop :=
  (∀ a, U a → 0 < a ∧ a < n) ∧
  ∀ d, 0 < d → d < n →
    (U d ↔ ∀ b, U b → b < d → Nat.Coprime (n-d) (n-b))

/-- The adjacent-input shift, with positivity explicit so it does not
accidentally shift offset zero or the endpoint into the truncated sum. -/
def Shift (B : Nat → Prop) (d : Nat) : Prop :=
  d = 1 ∨ (1 < d ∧ B (d-1))

theorem anchored_to_unanchored {n : Nat} {B : Nat → Prop}
    (hn : 0 < n) (h : Scan n B) : UnanchoredScan (n+1) (Shift B) := by
  constructor
  · intro d hd
    rcases hd with he | ⟨hd1,hb⟩
    · omega
    · have hB := h.1 _ hb
      omega
  · intro d hd0 hdn
    by_cases he : d = 1
    · subst d
      constructor
      · intro _ b hb hlt
        rcases hb with hb | ⟨hb,_⟩ <;> omega
      · intro _
        exact Or.inl rfl
    · have hd1 : 1 < d := by omega
      have hde : n+1-d = n-(d-1) := by omega
      constructor
      · intro hu b hb hlt
        have hB : B (d-1) := by
          rcases hu with hu | ⟨_,hu⟩
          · omega
          · exact hu
        have hc := (h.2 (d-1) (by omega) (by omega)).mp hB
        rw [hde]
        rcases hb with hb | ⟨hb1,hbB⟩
        · subst b
          rw [show n+1-1 = n by omega]
          exact hc.1
        · rw [show n+1-b = n-(b-1) by omega]
          exact hc.2 (b-1) hbB (by omega)
      · intro hc
        have hz := hc 1 (Or.inl rfl) hd1
        rw [hde, show n+1-1 = n by omega] at hz
        refine Or.inr ⟨hd1,(h.2 (d-1) (by omega) (by omega)).mpr ⟨hz,?_⟩⟩
        intro b hb hlt
        have hb0 := (h.1 b hb).1
        have hh := hc (b+1) (Or.inr ⟨by omega,by simpa using hb⟩) (by omega)
        rw [hde, show n+1-(b+1) = n-b by omega] at hh
        exact hh

theorem unanchored_to_anchored {n : Nat} {U : Nat → Prop}
    (hn : 0 < n) (h : UnanchoredScan (n+1) U) :
    Scan n (fun a => 0 < a ∧ a < n ∧ U (a+1)) := by
  have h1 : U 1 := by
    apply (h.2 1 (by omega) (by omega)).mpr
    intro b hb hlt
    have hh := h.1 b hb
    omega
  constructor
  · intro a ha
    exact ⟨ha.1,ha.2.1⟩
  · intro d hd0 hdn
    constructor
    · intro hd
      have hc := (h.2 (d+1) (by omega) (by omega)).mp hd.2.2
      constructor
      · have hh := hc 1 h1 (by omega)
        rwa [show n+1-(d+1) = n-d by omega, show n+1-1 = n by omega] at hh
      · intro b hb hlt
        have hh := hc (b+1) hb.2.2 (by omega)
        rwa [show n+1-(d+1) = n-d by omega, show n+1-(b+1) = n-b by omega] at hh
    · intro hc
      refine ⟨hd0,hdn,(h.2 (d+1) (by omega) (by omega)).mpr ?_⟩
      intro b hb hlt
      have hb0 := (h.1 b hb).1
      rw [show n+1-(d+1) = n-d by omega]
      by_cases he : b = 1
      · subst b
        rw [show n+1-1 = n by omega]
        exact hc.1
      · rw [show n+1-b = n-(b-1) by omega]
        exact hc.2 (b-1) ⟨by omega,by omega,by simpa [show b-1+1=b by omega] using hb⟩ (by omega)

end Erdos460.AllInputDeadline

#print axioms Erdos460.AllInputDeadline.prime_factor
#print axioms Erdos460.AllInputDeadline.common_prime
#print axioms Erdos460.AllInputDeadline.not_coprime
#print axioms Erdos460.AllInputDeadline.selected_eligible
#print axioms Erdos460.AllInputDeadline.actual_rejection_witness
#print axioms Erdos460.AllInputDeadline.forced_accept
#print axioms Erdos460.AllInputDeadline.deadline_sound
#print axioms Erdos460.AllInputDeadline.certified_blocked_rejects
#print axioms Erdos460.AllInputDeadline.envelope_sandwich
#print axioms Erdos460.AllInputDeadline.private_after_deadline
#print axioms Erdos460.AllInputDeadline.private_witness_unique
#print axioms Erdos460.AllInputDeadline.full_rejection_witness
#print axioms Erdos460.AllInputDeadline.owner_unique
#print axioms Erdos460.AllInputDeadline.prefix_witnesses
#print axioms Erdos460.AllInputDeadline.anchored_to_unanchored
#print axioms Erdos460.AllInputDeadline.unanchored_to_anchored
