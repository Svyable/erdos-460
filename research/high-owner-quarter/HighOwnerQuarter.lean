import OwnerWheel

set_option warningAsError true

namespace Erdos460.HalfRough

/-- The first prime omitted from the anchor's prime divisors is selected.
The anchor is tested at zero; all actual selected offsets are strict. -/
theorem first_missing_prime_selected {n b : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (hb : b.Prime) (hbn : b < n)
    (hmiss : ¬ b ∣ n)
    (hsmall : ∀ r, r.Prime → r < b → r ∣ n) : B b := by
  apply (hG b).mpr
  refine ⟨hb.pos,hbn,?_⟩
  intro c hc _
  by_contra hbad
  obtain ⟨r,hr,hrb,hrc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hgap := Nat.dvd_sub hrc hrb
  rw [show n-c-(n-b)=b-c by omega] at hgap
  have hrle := Nat.le_of_dvd (by omega : 0 < b-c) hgap
  by_cases hlt : r < b
  · have hrd := Nat.dvd_sub (hsmall r hr hlt) hrb
    rw [show n-(n-b)=b by omega] at hrd
    have hcop := (Nat.coprime_primes hr hb).mpr (by omega : r≠b)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,dvd_refl _,hrd⟩) hcop
  · have he : r=b := by omega
    subst r
    have hd := Nat.dvd_add hrb (dvd_refl b)
    rw [show n-b+b=n by omega] at hd
    exact hmiss hd

/-- A mask with first missing prime b and n≡b modulo every larger prime
up to the target eliminates all small target factors except its witness p.
The two exceptional congruence tests at primes ≤b are explicit. -/
theorem high_owner_small_factor {n b p : ℕ}
    (_hb : b.Prime) (hp : p.Prime) (hb2 : 2 < b) (hbp : b < p)
    (han : b+2*p < n)
    (hsmall : ∀ r, r.Prime → r < b → r ∣ n)
    (hlarge : ∀ r, r.Prime → b < r → r ≤ b+2*p → r ∣ n-b)
    (havoid : ∀ r, r.Prime → r < b → ¬ r ∣ b+2*p)
    (hbavoid : ¬ b ∣ n-(b+2*p))
    {r : ℕ} (hr : r.Prime) (hrle : r ≤ b+2*p)
    (hrd : r ∣ n-(b+2*p)) : r=p := by
  rcases lt_trichotomy r b with hlt | he | hgt
  · have hd := Nat.dvd_sub (hsmall r hr hlt) hrd
    rw [show n-(n-(b+2*p))=b+2*p by omega] at hd
    exact False.elim (havoid r hr hlt hd)
  · exact False.elim (hbavoid (he ▸ hrd))
  · have hd := Nat.dvd_sub (hlarge r hr hgt hrle) hrd
    rw [show n-b-(n-(b+2*p))=2*p by omega] at hd
    rcases hr.dvd_mul.mp hd with htwo | hprime
    · have := Nat.le_of_dvd (by decide : 0<2) htwo
      omega
    · by_contra hne
      have hcop := (Nat.coprime_primes hr hp).mpr hne
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,dvd_refl _,hprime⟩) hcop

/-- Every actual target from the mask is quarter-rough, has positive
owner b and unique blocker p, without restricting the large factors of n.
The same endpoint n and strict offsets are retained throughout. -/
theorem high_owner_quarter_rejection {n b p : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (hb : b.Prime) (hp : p.Prime)
    (hb2 : 2 < b) (hbp : b < p) (han : b+2*p < n)
    (hmiss : ¬ b ∣ n)
    (hsmall : ∀ r, r.Prime → r < b → r ∣ n)
    (hlarge : ∀ r, r.Prime → b < r → r ≤ b+2*p → r ∣ n-b)
    (havoid : ∀ r, r.Prime → r < b → ¬ r ∣ b+2*p)
    (hbavoid : ¬ b ∣ n-(b+2*p)) :
    B b ∧ OwnerTarget n b p ∧ ¬ B (b+2*p) ∧
    (∀ c < b+2*p, Active true B c → ∀ r, r.Prime →
       r ∣ n-(b+2*p) → r ∣ n-c → c=b ∧ r=p) := by
  have hbB := first_missing_prime_selected hG hb (by omega) hmiss hsmall
  have hpd := hlarge p hp hbp (by omega)
  have hpa := Nat.dvd_sub hpd (dvd_mul_left p 2)
  rw [show n-b=(n-(b+2*p))+2*p by omega, Nat.add_sub_cancel] at hpa
  have hfactor := fun r hr hle hd =>
    high_owner_small_factor hb hp hb2 hbp han hsmall hlarge havoid hbavoid
      (r:=r) hr hle hd
  have hrough : Quarter n (b+2*p) := by
    intro r hr hd
    by_contra! hn
    have he := hfactor r hr (by omega) hd
    omega
  refine ⟨hbB,⟨hp,hb.pos,han,hpd,hrough⟩,?_,?_⟩
  · intro haB
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,hpd⟩)
      (((hG _).mp haB).2.2 b (by omega) (Or.inl hbB))
  · intro c hc hcA r hr hra hrc
    have hd := Nat.dvd_sub hrc hra
    rw [show n-c-(n-(b+2*p))=b+2*p-c by omega] at hd
    have hrle := Nat.le_of_dvd (by omega : 0<b+2*p-c) hd
    have he := hfactor r hr (by omega) hra
    subst r
    refine ⟨?_,rfl⟩
    rcases lt_trichotomy c b with hcb | hcb | hbc
    · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpd,hrc⟩)
        (((hG b).mp hbB).2.2 c hcb hcA))
    · exact hcb
    · rcases hcA with hcB | ⟨_,hz⟩
      · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hrc,hpd⟩)
          (((hG c).mp hcB).2.2 b hbc (Or.inl hbB)))
      · omega

#print axioms first_missing_prime_selected
#print axioms high_owner_small_factor
#print axioms high_owner_quarter_rejection

end Erdos460.HalfRough
