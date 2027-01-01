module
prelude
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Mod
public import Init.Omega
public import Init.RCases
public import Init.Classical
public import Init.ByCases
public import Init.TacticsExtra
@[expose] public section
/- Includes definitions and basic lemmas from Svyable/erdos-460, research/AcquisitionFixedPoint.lean (MIT). -/

/-! Definition-zero model for the strict anchored Erdős 460 process.
The sentinel n means "not acquired in the strict prefix".
No Mathlib or analytic results are assumed. -/
namespace Erdos460.Acquisition

/-- Elementary primality predicate, to keep the equivalence core-only. -/
def Prime (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem prime_factor {m : Nat} (hm : 1 < m) :
    ∃ p, Prime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : Prime m
    · exact ⟨m,h,Nat.dvd_refl m⟩
    · classical
      have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        by_cases he : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m
        · exact he
        · exact False.elim (h ⟨hm, fun d hd => by
            by_cases h1 : d = 1
            · exact Or.inl h1
            · by_cases h2 : d = m
              · exact Or.inr h2
              · exact False.elim (he ⟨d,hd,h1,h2⟩)⟩)
      obtain ⟨d,hd,h1,h2⟩ := hex
      have hd0 : d ≠ 0 := by
        intro h0
        subst d
        simp at hd
        omega
      have hle := Nat.le_of_dvd (by omega : 0 < m) hd
      obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpd hd⟩

theorem coprime_iff_no_common_prime {m k : Nat} (hm : 0 < m) :
    Nat.Coprime m k ↔ ∀ p, Prime p → p ∣ m → ¬ p ∣ k := by
  constructor
  · intro hc p hp hpm hpk
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpm hpk hc
  · intro h
    by_cases hc : Nat.Coprime m k
    · exact hc
    · have hgpos := Nat.gcd_pos_of_pos_left k hm
      change Nat.gcd m k ≠ 1 at hc
      obtain ⟨p,hp,hpd⟩ := prime_factor (by omega : 1 < Nat.gcd m k)
      exact False.elim (h p hp
        (Nat.dvd_trans hpd (Nat.gcd_dvd_left m k))
        (Nat.dvd_trans hpd (Nat.gcd_dvd_right m k)))

/-- Anchor zero is included, strictly below n. It has zero acquisition
weight by convention, not reciprocal 1/0. -/
def Greedy (n : Nat) (S : Nat → Prop) : Prop :=
  ∀ d, S d ↔ d < n ∧ ∀ a, a < d → S a → Nat.Coprime (n-d) (n-a)

/-- No earlier selected owner of any prime dividing the current mark. -/
def Fresh (n : Nat) (tau : Nat → Nat) (d : Nat) : Prop :=
  d < n ∧ ∀ p, Prime p → p ∣ n-d → d ≤ tau p

/-- Exact self-consistency: each prime has at most one owner; its owner
is precisely a fresh offset incident to it. Nonprimes are canonicalized
to n, so equality of complete schedules has a literal meaning. -/
structure Schedule (n : Nat) (tau : Nat → Nat) : Prop where
  bounded : ∀ p, tau p ≤ n
  nonprime : ∀ p, ¬ Prime p → tau p = n
  owns : ∀ p, Prime p → ∀ d, d < n →
    (tau p = d ↔ Fresh n tau d ∧ p ∣ n-d)

theorem greedy_zero {n : Nat} {S : Nat → Prop} (h : Greedy n S) (hn : 0 < n) :
    S 0 := (h 0).mpr ⟨hn, fun a ha => by omega⟩

theorem greedy_pairwise {n : Nat} {S : Nat → Prop} (h : Greedy n S)
    {a b : Nat} (ha : S a) (hb : S b) (hne : a ≠ b) :
    Nat.Coprime (n-a) (n-b) := by
  by_cases hab : a < b
  · exact ((h b).mp hb).2 a hab ha |>.symm
  · exact ((h a).mp ha).2 b (by omega) hb

theorem unique_owner {n : Nat} {S : Nat → Prop} (h : Greedy n S)
    {p a b : Nat} (hp : Prime p) (ha : S a) (hb : S b)
    (hpa : p ∣ n-a) (hpb : p ∣ n-b) : a = b := by
  by_cases he : a = b
  · exact he
  · exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpa hpb
      (greedy_pairwise h ha hb he))

end Erdos460.Acquisition

/-! Exact description of the selected proper tail on even endpoints with
a fixed odd centre c > 1. Uses the anchored greedy specification. -/
namespace Erdos460.Acquisition.OddCore

structure Profile (c B n : Nat) : Prop where
  gt : 1 < c
  odd : c % 2 = 1
  lt : B < n
  even : 2 ∣ n
  dvd : ∀ q, Prime q → q ≠ 2 → q ≤ B → q ∣ n-c

def ProperAt (n a : Nat) : Prop := ∃ p, Prime p ∧ p ≤ a ∧ p ∣ n-a

variable {c B n a b p q : Nat} {S : Nat → Prop}

theorem odd_prime (hp : Prime p) (hne : p ≠ 2) : p%2=1 := by
  by_cases h : 2 ∣ p
  · exact False.elim (hne ((hp.2 2 h).resolve_left (by decide)).symm)
  · omega

theorem halve (hp : Prime p) (hne : p ≠ 2) (hd : p ∣ a) (ha : 2 ∣ a) :
    2*p ∣ a := by
  obtain ⟨k,hk⟩ := hd
  have he : 2 ∣ k := by
    have hpo := odd_prime hp hne
    have heq : p*k = 2*((p/2)*k)+k := by
      have step := congrArg (fun x : Nat => x * k) (show p=2*(p/2)+1 by omega)
      change p*k = (2*(p/2)+1)*k at step
      rw [step]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    omega
  obtain ⟨j,hj⟩ := he
  exact ⟨j, by rw [hk,hj,← Nat.mul_assoc,Nat.mul_comm p 2]⟩

theorem single (hq : Prime q) (hq2 : q ≠ 2) (hp : Prime p) (hd : q ∣ 2*p) : q=p := by
  obtain ⟨k,hk⟩ := halve hq hq2 hd (Nat.dvd_mul_right _ _)
  rw [Nat.mul_assoc] at hk
  have he : p=q*k := by omega
  exact (hp.2 q ⟨k,he⟩).resolve_left (by have := hq.1; omega)

theorem centre_rejected (h : Profile c B n) (g : Greedy n S) (hc : c ≤ B) : ¬ S c := by
  intro hs
  have hn := h.lt
  have ht := h.gt
  have ho := h.odd
  obtain ⟨p,hp,hd⟩ := prime_factor ht
  have hne : p ≠ 2 := by intro he; subst p; omega
  have hpB := Nat.le_trans (Nat.le_of_dvd (by omega : 0<c) hd) hc
  have hpnc := h.dvd p hp hne hpB
  have hpn := Nat.dvd_add hpnc hd
  rw [Nat.sub_add_cancel (by omega : c≤n)] at hpn
  have hb := greedy_pairwise g hs (greedy_zero g (by omega)) (by omega : c ≠ 0)
  exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpnc hpn hb

theorem even_rejected (h : Profile c B n) (g : Greedy n S) (ha : S a) (hpos : 0<a) :
    ¬ 2 ∣ n-a := by
  intro hd
  have hlt := (g _).mp ha |>.1
  have hb := greedy_pairwise g ha (greedy_zero g (by omega)) (by omega : a≠0)
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) hd h.even hb

theorem force_or_earlier (h : Profile c B n) (g : Greedy n S) (hp : Prime p)
    (hb : c+2*p ≤ B) :
    S (c+2*p) ∨ ∃ b, b<c+2*p ∧ S b ∧ p ∣ n-b := by
  have hn := h.lt
  have he := h.even
  have ho := h.odd
  by_cases hs : S (c+2*p)
  · exact Or.inl hs
  right
  apply Classical.byContradiction
  intro hnone
  apply hs
  apply (g _).mpr
  refine ⟨by omega,?_⟩
  intro b hbl hsel
  apply (coprime_iff_no_common_prime (by omega)).mpr
  intro q hq hqd hqb
  have hd := Nat.dvd_sub hqb hqd
  rw [show n-b-(n-(c+2*p))=c+2*p-b by omega] at hd
  have hmax := Nat.le_of_dvd (by omega : 0<c+2*p-b) hd
  have hq2 : q ≠ 2 := by intro heq; subst q; omega
  have hmul := Nat.dvd_sub (h.dvd q hq hq2 (by omega)) hqd
  rw [show n-c-(n-(c+2*p))=2*p by omega] at hmul
  have eq := single hq hq2 hp hmul
  subst q
  exact hnone ⟨b,hbl,hsel,hqb⟩

theorem selected_proper_iff (h : Profile c B n) (g : Greedy n S) (ha : 3*c<a)
    (hb : a≤B) :
    S a ∧ ProperAt n a ↔ ∃ p, Prime p ∧ c<p ∧ a=c+2*p := by
  have hc := h.gt
  have hn := h.lt
  have ho := h.odd
  have he := h.even
  constructor
  · rintro ⟨hs,p,hp,hpa,hpd⟩
    have h2 := even_rejected h g hs (by omega)
    have hp2 : p ≠ 2 := by intro h'; subst p; exact h2 hpd
    have hgap := Nat.dvd_sub (h.dvd p hp hp2 (by omega)) hpd
    rw [show n-c-(n-a)=a-c by omega] at hgap
    have hmul := halve hp hp2 hgap (by omega)
    have hle := Nat.le_of_dvd (by omega : 0<a-c) hmul
    by_cases heq : a=c+2*p
    · exact ⟨p,hp,by omega,heq⟩
    have hd := Nat.dvd_sub (h.dvd p hp hp2 (by omega)) (Nat.dvd_mul_left p 2)
    rw [show n-c-2*p=n-(c+2*p) by omega] at hd
    rcases force_or_earlier h g hp (by omega) with hdsel | ⟨b,hbl,hbs,hbd⟩
    · have := unique_owner g hp hs hdsel hpd hd
      omega
    · have := unique_owner g hp hs hbs hpd hbd
      omega
  · rintro ⟨p,hp,hcp,rfl⟩
    have hp2 : p ≠ 2 := by omega
    have hpodd := odd_prime hp hp2
    have hd := Nat.dvd_sub (h.dvd p hp hp2 (by omega)) (Nat.dvd_mul_left p 2)
    rw [show n-c-2*p=n-(c+2*p) by omega] at hd
    refine ⟨?_,p,hp,by omega,hd⟩
    rcases force_or_earlier h g hp hb with hs | ⟨b,hbl,hbs,hbd⟩
    · exact hs
    have hgap := Nat.dvd_sub hbd hd
    rw [show n-b-(n-(c+2*p))=c+2*p-b by omega] at hgap
    obtain ⟨k,hk⟩ := hgap
    have hk3 : k<3 := by
      by_cases ht : 3 ≤ k
      · have := Nat.mul_le_mul_left p ht
        omega
      · omega
    have hkcases : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases hkcases with rfl | rfl | rfl
    · simp at hk
      omega
    · simp at hk
      exact False.elim (even_rejected h g hbs (by omega) (by omega))
    · have hbc : b=c := by omega
      subst b
      exact False.elim (centre_rejected h g (by omega) hbs)

#print axioms selected_proper_iff
end Erdos460.Acquisition.OddCore
