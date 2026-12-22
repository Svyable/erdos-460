import Trough460

namespace ErdosGen.Depth460

/-- A shifted composite with a small prime factor, anywhere in the strict scan. -/
def Leak (n H a : Nat) : Prop :=
  3 < a ∧ a < n ∧ a ∈ scan true n a ∧
    ∃ q, PrimeNat q ∧ q ≤ H ∧ q < a-2 ∧ q ∣ a-2

private theorem gap_eq {d q : Nat} (hd : 0 < d) (hlt : d < 2*q) (h : q ∣ d) :
    d = q := by
  obtain ⟨k,hk⟩ := h
  by_cases hz : k = 0
  · simp [hz] at hk
    omega
  by_cases ho : k = 1
  · simpa [ho] using hk
  have := Nat.mul_le_mul_left q (show 2 ≤ k by omega)
  omega

private theorem odd_prime {q : Nat} (hq : PrimeNat q) (h : 2 < q) : ¬ 2 ∣ q := by
  intro hd
  rcases hq.2 2 hd with he|he <;> omega

/-- Beyond the frozen horizon, through 2H+2, only the anchor can interfere. -/
theorem doubled_retry {n H p : Nat} (hc : CenterTwo n H) (hH : 4 ≤ H)
    (hp : PrimeNat p) (hp2 : 2 < p) (hl : p ≤ 2*H) (hn : p+2 < n) :
    p+2 ∉ scan true n (p+2) ↔ PrimeNat (p+2) ∧ p+2 ∣ n := by
  have he := centered_two_dvd_n (by omega : 2 ≤ n) (by omega) hc
  constructor
  · intro hf
    obtain ⟨b,hb,hs,q,hq,hd,hgap⟩ :=
      rejected_prime_owner (anchor:=true) (by omega) hn hf
    have hpos : 0 < p+2-b := by omega
    have hbig : H < q := by
      by_cases h : q ≤ H
      · have ht := Nat.dvd_sub (hc q hq h) hd
        rw [show n-2-(n-(p+2))=p by omega] at ht
        have := hq.1
        rcases hp.2 q ht with h1|heq
        · omega
        subst q
        have := gap_eq hpos (by omega) hgap
        have hb2 : b=2 := by omega
        subst b
        exact False.elim (anchored_prime_reject (by decide) (by omega) prime_two he
          (Nat.dvd_refl 2) ((scan_at_deadline true n _ 2 (by omega)).mp hs))
      · omega
    have ho := odd_prime hp hp2
    have hqo := odd_prime hq (by omega)
    have hg := gap_eq hpos (by omega) hgap
    have hb0 : b=0 := by
      by_cases hz : b=0
      · exact hz
      have hev : 2 ∣ b := by omega
      exact False.elim (anchored_prime_reject (by omega) (by omega) prime_two he hev
        ((scan_at_deadline true n _ b (by omega)).mp hs))
    have heq : q=p+2 := by omega
    rw [heq] at hd hq
    have ht := Nat.dvd_add hd (Nat.dvd_refl (p+2))
    rw [show n-(p+2)+(p+2)=n by omega] at ht
    exact ⟨hq,ht⟩
  · rintro ⟨hq,hd⟩
    exact anchored_prime_reject (by omega) hn hq hd (Nat.dvd_refl _)

theorem shifted_divisor {n H a q : Nat} (hc : CenterTwo n H)
    (hq : PrimeNat q) (hl : q ≤ H) (ha : 2 ≤ a) (hd : q ∣ a-2) :
    q ∣ n-a := by
  have h := Nat.dvd_sub (hc q hq hl) hd
  rwa [show n-2-(a-2)=n-a by omega] at h

/-- A leak forces a twin prime straddling H and divisibility of n itself. -/
theorem leak_twin {n H a : Nat} (hc : CenterTwo n H) (hH : 4 ≤ H)
    (ha : Leak n H a) :
    ∃ q, PrimeNat q ∧ q ≤ H ∧ H < q+2 ∧ PrimeNat (q+2) ∧ q+2 ∣ n ∧
      q ∣ n-a ∧ q ∣ a-2 := by
  obtain ⟨ha,hn,hs,q,hq,hl,ht,hd⟩ := ha
  have hqa := shifted_divisor hc hq hl (by omega) hd
  have h2 : 2 < q := by
    have := hq.1
    by_cases h : q=2
    · subst q
      have he := Nat.dvd_add hd (Nat.dvd_refl 2)
      rw [show a-2+2=a by omega] at he
      exact False.elim (anchored_prime_reject (by omega) hn prime_two
        (centered_two_dvd_n (by omega) (by omega) hc) he hs)
    · omega
  have hf : q+2 ∉ scan true n (q+2) := by
    intro hm
    have hb := shifted_divisor (a:=q+2) hc hq hl (by omega) (by simp)
    exact reject_from_owner (by omega) (by omega) hm hq hqa hb hs
  obtain ⟨htw,hnq⟩ := (doubled_retry hc hH hq h2 (by omega) (by omega)).mp hf
  have hu : H < q+2 := by
    by_cases h : q+2 ≤ H
    · have ht' := Nat.dvd_sub hnq (hc (q+2) htw h)
      rw [show n-(n-2)=2 by omega] at ht'
      have := Nat.le_of_dvd (by decide : 0 < (2:Nat)) ht'
      omega
    · omega
  exact ⟨q,hq,hl,hu,htw,hnq,hqa,hd⟩

/-- One exception globally, even when the two offsets lie in different bands. -/
theorem leak_unique {n H a b : Nat} (hc : CenterTwo n H) (hH : 4 ≤ H)
    (ha : Leak n H a) (hb : Leak n H b) : a = b := by
  obtain ⟨q,hq,hl,hu,_,_,hqa,_⟩ := leak_twin hc hH ha
  obtain ⟨r,hr,hl',hu',_,_,hrb,_⟩ := leak_twin hc hH hb
  have := odd_prime hq (by omega)
  have := odd_prime hr (by omega)
  have he : q=r := by omega
  rw [←he] at hrb
  obtain ⟨ha,_,hsa,_⟩ := ha
  obtain ⟨hb,_,hsb,_⟩ := hb
  by_cases hab : a < b
  · exact False.elim (reject_from_owner (by omega) hab hsa hq hrb hqa hsb)
  by_cases hba : b < a
  · exact False.elim (reject_from_owner (by omega) hba hsb hq hqa hrb hsa)
  omega

/-- At every depth at once, a selected shifted composite below the power
threshold must spend the unique exception. -/
theorem shallow_composite_leaks {n H a : Nat} (ha : 3 < a) (hn : a < n)
    (hs : a ∈ scan true n a) (hcomp : ¬ PrimeNat (a-2))
    (l : List Nat) (he : l.prod = a-2) (hp : ∀ p ∈ l, PrimeNat p)
    (hlt : a-2 < (H+1)^l.length) : Leak n H a := by
  refine ⟨ha,hn,hs,?_⟩
  apply Classical.byContradiction
  intro hf
  have h := depth_budget (H+1) l (by
    intro q hq
    have hd := member_dvd_product l hq
    rw [he] at hd
    have := Nat.le_of_dvd (by omega : 0 < a-2) hd
    have hne : q ≠ a-2 := fun e => hcomp (e ▸ hp q hq)
    by_cases h : q ≤ H
    · exact False.elim (hf ⟨q,hp q hq,h,by omega,hd⟩)
    · omega)
  omega

/-- Two independent factor counts at the same endpoint. No exception for rough marks. -/
theorem rough_joint_height {n H a : Nat} (hc : CenterTwo n H)
    (ha : 3 < a) (hn : a < n) (hr : Rough PrimeNat n a)
    (l m : List Nat) (hl : l.prod = a-2) (hm : m.prod = n-a)
    (pl : ∀ p ∈ l, PrimeNat p) (pm : ∀ p ∈ m, PrimeNat p) :
    (H+1)^l.length + 2 + ((H+1)^l.length + 3)^m.length ≤ n := by
  have h := depth_budget (H+1) l (by
    intro q hq
    have hd := member_dvd_product l hq
    rw [hl] at hd
    have := Nat.le_of_dvd (by omega : 0 < a-2) hd
    by_cases h : q ≤ H
    · exact False.elim (hr q (pl q hq) (by omega)
        (shifted_divisor hc (pl q hq) h (by omega) hd))
    · omega)
  have h' := depth_budget ((H+1)^l.length + 3) m (by
    intro q hq
    have hd := member_dvd_product m hq
    rw [hm] at hd
    by_cases hx : q ≤ a
    · exact False.elim (hr q (pm q hq) hx hd)
    · omega)
  omega

private theorem square_leak {n H a : Nat} (hH : 4 ≤ H) (ha : 3 < a)
    (hn : a < n) (hs : a ∈ scan true n a) (hc : ¬ PrimeNat (a-2))
    (hlt : a-2 < (H+1)^2) : Leak n H a := by
  obtain ⟨l,he,hp⟩ := prime_factor_list (a-2) (by omega)
  have hl : 2 ≤ l.length := by
    cases l with
    | nil => simp at he; omega
    | cons p t =>
      cases t with
      | nil =>
        have he' : p=a-2 := by simpa using he
        exact False.elim (hc (he' ▸ hp p (by simp)))
      | cons => simp
  exact shallow_composite_leaks ha hn hs hc l he hp
    (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hl))

theorem square_window {n H a b : Nat} (hc : CenterTwo n H) (hH : 4 ≤ H)
    (ha : 3 < a) (han : a < n) (hsa : a ∈ scan true n a)
    (hca : ¬ PrimeNat (a-2)) (hla : a-2 < (H+1)^2)
    (hb : 3 < b) (hbn : b < n) (hsb : b ∈ scan true n b)
    (hcb : ¬ PrimeNat (b-2)) (hlb : b-2 < (H+1)^2) : a=b :=
  leak_unique hc hH (square_leak hH ha han hsa hca hla)
    (square_leak hH hb hbn hsb hcb hlb)

theorem sharp_leak : CenterTwo 182 6 ∧ Leak 182 6 27 := by
  refine ⟨(primorial_div_iff 6 180).mp (by decide), by decide, by decide,
    by decide, 5, (primeB_iff 5).mp (by decide), by decide, by decide, by decide⟩

/-- At 2H+3 a positive owner can intervene. -/
theorem next_failure : CenterTwo 92 6 ∧ PrimeNat 13 ∧ ¬ 15 ∣ (92:Nat) ∧
    15 ∉ scan true 92 15 := by
  exact ⟨(primorial_div_iff 6 90).mp (by decide), (primeB_iff 13).mp (by decide),
    by decide, by decide⟩

#print axioms doubled_retry
#print axioms leak_twin
#print axioms leak_unique
#print axioms shallow_composite_leaks
#print axioms rough_joint_height
#print axioms square_window
#print axioms sharp_leak
#print axioms next_failure

end ErdosGen.Depth460
