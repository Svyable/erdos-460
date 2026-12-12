import IntegerResidueDivergence
import AnchorPerturbation

namespace Erdos460.IntegerResidue
open Acquisition
open scoped BigOperators

/-- A fixed wheel records exactly the exceptional prime residues.
Primes dividing M disagree with r; all other primes through D agree. -/
def WheelAgreement (n r M D : ℕ) : Prop :=
  0 < M ∧ r ≤ n ∧ Nat.Coprime (n-r) M ∧
    ∀ q, Nat.Prime q → q ≤ D → ¬ q ∣ M → q ∣ n-r

/-- If a candidate has only one possible small blocking prime p,
then p has an actual selected owner no later than the candidate. -/
theorem unique_small_factor_owner {n d p : ℕ} {S : ℕ → Prop}
    (hg : Greedy n S) (hd : d<n) (hp : Nat.Prime p) (hpd : p ∣ n-d)
    (hu : ∀ q, Nat.Prime q → q ≤ d → q ∣ n-d → q=p) :
    ∃ e, e≤d ∧ S e ∧ p ∣ n-e := by
  classical
  by_cases hs : S d
  · exact ⟨d,le_rfl,hs,hpd⟩
  · let tau := owner n S
    have hl : Ledger n tau := schedule_to_ledger (greedy_to_schedule hg)
    have hm : 1<n-d := by
      have hle := Nat.le_of_dvd (by omega : 0<n-d) hpd
      have := hp.one_lt
      omega
    obtain ⟨q,hq,hqd,hqt⟩ := hl.coverage d hd hm
    have hlt : tau q<d := by
      by_cases he : tau q=d
      · have hf := (ledger_to_schedule hl).owns q hq d hd
        have hfresh := (hf.mp he).1
        exact False.elim (hs ((greedy_iff_fresh hg d).mpr hfresh))
      · omega
    have hqowner := hl.incidence q hq (by omega)
    have hgap := Nat.dvd_sub hqowner hqd
    rw [show n-tau q-(n-d)=d-tau q by omega] at hgap
    have hle := Nat.le_of_dvd (by omega : 0<d-tau q) hgap
    have heq := hu q ((prime_iff_nat q).mp hq) (by omega) hqd
    subst q
    have hspec := (ledger_to_schedule hl).owns p ((prime_iff_nat p).mpr hp)
      (tau p) (by omega)
    have hf := (hspec.mp rfl).1
    exact ⟨tau p,by omega,(greedy_iff_fresh hg _).mpr hf,hqowner⟩

/-- The same owner extraction works with an extra fixed restriction,
provided the final candidate satisfies it. -/
theorem restricted_small_factor_owner {n d p : ℕ} {F T : ℕ → Prop}
    (ht : Restricted n F T) (hd : d<n) (hf : F d)
    (_hp : Nat.Prime p) (hpd : p ∣ n-d)
    (hu : ∀ q, Nat.Prime q → q ≤ d → q ∣ n-d → q=p) :
    ∃ e, e≤d ∧ T e ∧ p ∣ n-e := by
  classical
  by_cases hs : T d
  · exact ⟨d,le_rfl,hs,hpd⟩
  · have he : ∃ e, e<d ∧ T e ∧ ¬ Nat.Coprime (n-d) (n-e) := by
      by_cases he : ∃ e, e<d ∧ T e ∧ ¬ Nat.Coprime (n-d) (n-e)
      · exact he
      · exfalso
        apply hs
        apply (ht d).mpr
        refine ⟨hd,hf,?_⟩
        intro e he' hTe
        by_cases hc : Nat.Coprime (n-d) (n-e)
        · exact hc
        · exact False.elim (he ⟨e,he',hTe,hc⟩)
    obtain ⟨e,he,hTe,hc⟩ := he
    have hex : ∃ q, Acquisition.Prime q ∧ q∣n-d ∧ q∣n-e := by
      by_cases h : ∃ q, Acquisition.Prime q ∧ q∣n-d ∧ q∣n-e
      · exact h
      · exfalso
        apply hc
        apply (coprime_iff_no_common_prime (by omega : 0<n-d)).mpr
        intro q hq hqd hqe
        exact h ⟨q,hq,hqd,hqe⟩
    obtain ⟨q,hq,hqd,hqe⟩ := hex
    have hgap := prime_conflict_gap he hd hqd hqe
    have hql := Nat.le_of_dvd (by omega : 0<d-e) hgap
    have heq := hu q ((prime_iff_nat q).mp hq) (by omega) hqd
    subst q
    exact ⟨e,by omega,hTe,hqe⟩

theorem unrestricted_is_restricted {n : ℕ} {S : ℕ → Prop}
    (hg : Greedy n S) : Restricted n (fun _ => True) S := by
  intro d
  simpa only [true_and] using hg d

/-- The multiplier M removes every exceptional prime from the final
candidate; an earlier owner of p is just as useful as that candidate. -/
theorem restricted_wheel_prime_owner {n r M D p : ℕ} {F S : ℕ → Prop}
    (hg : Restricted n F S) (hw : WheelAgreement n r M D)
    (hf : F (r+M*p)) (hr : ¬ S r) (hp : Nat.Prime p) (hrp : r<p) (hMp : M<p)
    (hD : r+M*p≤D) (hn : r+M*p<n) :
    ∃ e k, S e ∧ 0<k ∧ k≤M ∧ e=r+k*p := by
  obtain ⟨hM,hrn,hcop,hagree⟩ := hw
  have hpm : ¬ p∣M := by
    intro hd
    have := Nat.le_of_dvd hM hd
    omega
  have hprod : p≤M*p := by
    simpa using Nat.mul_le_mul_right p (show 1≤M by omega)
  have hpr := hagree p hp (by omega) hpm
  have hpd : p∣n-(r+M*p) := by
    have hh := Nat.dvd_sub hpr (Nat.dvd_mul_left p M)
    rwa [show n-r-M*p=n-(r+M*p) by omega] at hh
  have hu (q : ℕ) (hq : Nat.Prime q) (hql : q≤r+M*p)
      (hqd : q∣n-(r+M*p)) : q=p := by
    have hqm : ¬ q∣M := by
      intro hqm
      have hqmp : q∣M*p := Nat.dvd_trans hqm (Nat.dvd_mul_right M p)
      have hh := Nat.dvd_add hqd hqmp
      rw [show n-(r+M*p)+M*p=n-r by omega] at hh
      exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt hh hqm hcop
    have hqr := hagree q hq (by omega) hqm
    have hqmp := Nat.dvd_sub hqr hqd
    rw [show n-r-(n-(r+M*p))=M*p by omega] at hqmp
    rcases hq.dvd_mul.mp hqmp with h|h
    · exact False.elim (hqm h)
    · rcases hp.eq_one_or_self_of_dvd q h with h|h
      · have := hq.one_lt
        omega
      · exact h
  obtain ⟨e,he,hs,hpe⟩ := restricted_small_factor_owner hg hn hf hp hpd hu
  have her : r<e := by
    by_cases h : e<r
    · have hd := Nat.dvd_sub hpe hpr
      rw [show n-e-(n-r)=r-e by omega] at hd
      have hl := Nat.le_of_dvd (by omega : 0<r-e) hd
      omega
    · by_cases heq : e=r
      · exact False.elim (hr (heq ▸ hs))
      · omega
  have hd := Nat.dvd_sub hpr hpe
  rw [show n-r-(n-e)=e-r by omega] at hd
  obtain ⟨k,hk⟩ := hd
  have heq : e=r+k*p := by rw [Nat.mul_comm] at hk; omega
  have hkpos : 0<k := by
    by_cases hz : k=0
    · simp [hz] at heq
      omega
    · omega
  have hkM : k≤M := by
    apply Nat.le_of_mul_le_mul_right _ hp.pos
    omega
  exact ⟨e,k,hs,hkpos,hkM,heq⟩

theorem wheel_prime_owner {n r M D p : ℕ} {S : ℕ → Prop}
    (hg : Greedy n S) (hw : WheelAgreement n r M D)
    (hr : ¬ S r) (hp : Nat.Prime p) (hrp : r<p) (hMp : M<p)
    (hD : r+M*p≤D) (hn : r+M*p<n) :
    ∃ e k, S e ∧ 0<k ∧ k≤M ∧ e=r+k*p :=
  restricted_wheel_prime_owner (unrestricted_is_restricted hg) hw trivial hr hp hrp hMp hD hn

theorem wheel_factor_injective {M p q i j : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hMp : M<p)
    (hj : 0 < j) (hjM : j ≤ M)
    (he : i*p=j*q) : p=q := by
  have hdiv : p∣j*q := by rw [←he]; exact Nat.dvd_mul_left p i
  rcases hp.dvd_mul.mp hdiv with h|h
  · have := Nat.le_of_dvd hj h
    omega
  · rcases hq.eq_one_or_self_of_dvd p h with h|h
    · have := hp.one_lt
      omega
    · exact h

/-- A rejected center of an eventually constant prime-residue pattern
forces divergence, even with finitely many exceptional residues. -/
theorem restricted_wheel_escape (r M : ℕ) (hM : 0<M) (C : ℝ) :
    ∃ D : ℕ, ∀ n > D, ∀ F S : ℕ → Prop,
      Restricted n F S → WheelAgreement n r M D →
      (∀ p, Nat.Prime p → max r M < p → r+M*p≤D → F (r+M*p)) →
      ¬ S r → C<realCost n S := by
  classical
  obtain ⟨P,hP,hmass⟩ := prime_tail_supply (max r M) (((M+1:ℕ):ℝ)*C)
  let D := r+M*P.sup id
  refine ⟨D,?_⟩
  intro n hn F S hg hw hF hr
  have hex (p : ℕ) (hp : p∈P) :
      ∃ e k, S e ∧ 0<k ∧ k≤M ∧ e=r+k*p := by
    have hpr := hP p hp
    have hle : p≤P.sup id := Finset.le_sup (f := id) hp
    have hl := Nat.mul_le_mul_left M hle
    have hD : r+M*p≤D := by dsimp [D]; omega
    exact restricted_wheel_prime_owner hg hw (hF p hpr.1 hpr.2 hD) hr hpr.1
      (lt_of_le_of_lt (le_max_left _ _) hpr.2)
      (lt_of_le_of_lt (le_max_right _ _) hpr.2) hD (lt_of_le_of_lt hD hn)
  let e (p : ℕ) : ℕ := if hp : p∈P then Classical.choose (hex p hp) else 0
  have he (p : ℕ) (hp : p∈P) :
      ∃ k, S (e p) ∧ 0<k ∧ k≤M ∧ e p=r+k*p := by
    simpa [e,hp] using Classical.choose_spec (hex p hp)
  have hi : Set.InjOn e (P : Set ℕ) := by
    intro p hp q hq hEq
    have hp' : p∈P := hp
    have hq' : q∈P := hq
    obtain ⟨i,_,hip,hiM,hei⟩ := he p hp'
    obtain ⟨j,_,hjp,hjM,hej⟩ := he q hq'
    exact wheel_factor_injective (i := i) (j := j) (hP p hp').1 (hP q hq').1
      (lt_of_le_of_lt (le_max_right _ _) (hP p hp').2) hjp hjM (by omega)
  have ht := finite_prime_transport (n := n) (S := S) P e hi (by
    intro p hp
    obtain ⟨k,hs,hk,hkM,heq⟩ := he p hp
    have hp0 := (hP p hp).1.pos
    have hkp : 0<k*p := Nat.mul_pos hk hp0
    exact ⟨by omega,((hg (e p)).mp hs).1,hs⟩)
  have hc : (∑ p ∈ P, 1/(p:ℝ)) ≤
      ∑ p ∈ P, ((M+1:ℕ):ℝ)*(1/(e p:ℝ)) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨k,_,hk,hkM,heq⟩ := he p hp
    have hp0 := (hP p hp).1.pos
    have hkp : 0<k*p := Nat.mul_pos hk hp0
    have hrp := lt_of_le_of_lt (le_max_left r M) (hP p hp).2
    have hle := Nat.mul_le_mul_right p hkM
    have hbound : e p≤(M+1)*p := by rw [Nat.add_mul,Nat.one_mul]; omega
    have hpr : (0:ℝ)<p := by exact_mod_cast hp0
    have her : (0:ℝ)<e p := by exact_mod_cast (show 0<e p by omega)
    have hreal : (e p:ℝ)≤((M+1:ℕ):ℝ)*(p:ℝ) := by exact_mod_cast hbound
    rw [show ((M+1:ℕ):ℝ)*(1/(e p:ℝ))=((M+1:ℕ):ℝ)/(e p:ℝ) by ring]
    exact (div_le_div_iff₀ hpr her).mpr (by simpa [mul_comm] using hreal)
  rw [← Finset.mul_sum] at hc
  have hpos : (0:ℝ)<((M+1:ℕ):ℝ) := by positivity
  by_contra! hbad
  have hmul := mul_le_mul_of_nonneg_left (ht.trans hbad) hpos.le
  exact (not_lt_of_ge (hc.trans hmul)) hmass

theorem wheel_escape (r M : ℕ) (hM : 0<M) (C : ℝ) :
    ∃ D : ℕ, ∀ n > D, ∀ S : ℕ → Prop,
      Greedy n S → WheelAgreement n r M D → ¬ S r → C<realCost n S := by
  obtain ⟨D,hD⟩ := restricted_wheel_escape r M hM C
  exact ⟨D,fun n hn S hg hw hr =>
    hD n hn (fun _ => True) S (unrestricted_is_restricted hg) hw (fun _ _ _ _ => trivial) hr⟩

/-- When the residue center itself is selected, every subsequent
selected offset in the agreement prefix has only wheel prime factors
in its distance from that center. -/
theorem selected_center_smooth {n r M D d q : ℕ} {S : ℕ → Prop}
    (hg : Greedy n S) (hw : WheelAgreement n r M D)
    (hr : S r) (hd : S d) (hrd : r<d) (hD : d-r≤D)
    (hq : Nat.Prime q) (hqd : q∣d-r) : q∣M := by
  by_contra hqm
  have hle := Nat.le_of_dvd (by omega : 0<d-r) hqd
  have hqr := hw.2.2.2 q hq (by omega) hqm
  have hdn := ((hg d).mp hd).1
  have h := Nat.dvd_sub hqr hqd
  rw [show n-r-(d-r)=n-d by omega] at h
  exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt h hqr (((hg d).mp hd).2 r hrd hr)

theorem translated_wheel_escape (r M : ℕ) (hM : 0<M) (C : ℝ) :
    ∃ D : ℕ, ∀ n > D, ∀ A : Finset ℕ,
      TranslatedGreedy n (fun m => m ∈ A) →
      WheelAgreement n r M D →
      ¬ withAnchor n (fun m => m ∈ A) r →
      C < translatedWeight n A := by
  obtain ⟨D,hD⟩ := wheel_escape r M hM C
  refine ⟨D,?_⟩
  intro n hn A hg hw hr
  rw [← translated_weight_eq hg]
  exact hD n hn _ (translated_to_greedy hg) hw hr

end Erdos460.IntegerResidue

#print axioms Erdos460.IntegerResidue.unique_small_factor_owner
#print axioms Erdos460.IntegerResidue.wheel_prime_owner
#print axioms Erdos460.IntegerResidue.wheel_factor_injective
#print axioms Erdos460.IntegerResidue.wheel_escape
#print axioms Erdos460.IntegerResidue.selected_center_smooth

#print axioms Erdos460.IntegerResidue.translated_wheel_escape

#print axioms Erdos460.IntegerResidue.restricted_wheel_prime_owner
#print axioms Erdos460.IntegerResidue.restricted_wheel_escape

#print axioms Erdos460.IntegerResidue.restricted_small_factor_owner
