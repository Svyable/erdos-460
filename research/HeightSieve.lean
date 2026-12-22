import PeriodVariance

open Finset
namespace Erdos460.HeightSieve

def sift (A B H d : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (range H).filter fun i => d ∣ B+A*i ∧ ∀ p ∈ s, ¬ p ∣ B+A*i

noncomputable def den (s : Finset ℕ) : ℝ := ∏ p ∈ s, (((p:ℝ)-1)/p)
noncomputable def cost (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1+2/(p:ℝ))

theorem basic {A d : ℕ} (B H : ℕ) (hd : 0 < d) (ha : d.Coprime A) :
    |((sift A B H d ∅).card : ℝ) - (H:ℝ)/d| ≤ 1 := by
  let f := fun i => (B+A*i)%d
  have hi : Set.InjOn f (range d : Set ℕ) := by
    intro i h j k e
    have he : B+A*i ≡ B+A*j [MOD d] := e
    have h' : i % d = j % d := Nat.ModEq.cancel_left_of_coprime ha
      (Nat.ModEq.add_left_cancel' B he)
    rwa [Nat.mod_eq_of_lt (mem_range.mp h),Nat.mod_eq_of_lt (mem_range.mp k)] at h'
  have hf : (range d).image f = range d := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hd)
    · rw [card_image_of_injOn hi]
  obtain ⟨j,hj,hz⟩ := mem_image.mp (show 0 ∈ (range d).image f by rw [hf]; exact mem_range.mpr hd)
  let P := fun i => d ∣ B+A*i
  have hp : Function.Periodic P d := by
    intro i
    unfold P
    rw [Nat.mul_add,← Nat.add_assoc,Nat.dvd_add_left (Nat.dvd_mul_left d A)]
  have hc : d.count P = 1 := by
    rw [Nat.count_eq_card_filter_range,card_eq_one]
    refine ⟨j,?_⟩
    ext i
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨h,hp'⟩
      exact hi h hj ((Nat.mod_eq_zero_of_dvd hp').trans hz.symm)
    · rintro rfl
      exact ⟨hj,Nat.dvd_of_mod_eq_zero hz⟩
  have hh (k : ℕ) : ((range (k*d)).filter P).card = k := by
    rw [DensityOne.card_filter_range_mul_of_periodic P hp,hc,mul_one]
  have hn : H/d*d ≤ H := Nat.div_mul_le_self _ _
  have hu : H < (H/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hl : H/d ≤ ((range H).filter P).card := (hh _).symm.le.trans
    (card_le_card (filter_subset_filter _ (range_mono hn)))
  have hr : ((range H).filter P).card ≤ H/d+1 :=
    (card_le_card (filter_subset_filter _ (range_mono hu.le))).trans_eq (hh _)
  have ed : (0:ℝ)<d := by exact_mod_cast hd
  have e1 : ((H/d:ℕ):ℝ) ≤ (H:ℝ)/d := (le_div_iff₀ ed).mpr (by exact_mod_cast hn)
  have e2 : (H:ℝ)/d < ((H/d:ℕ):ℝ)+1 := (div_lt_iff₀ ed).mpr (by exact_mod_cast hu)
  have e3 : ((H/d:ℕ):ℝ) ≤ ((range H).filter P).card := by exact_mod_cast hl
  have e4 : (((range H).filter P).card:ℝ) ≤ ((H/d:ℕ):ℝ)+1 := by exact_mod_cast hr
  have eq : sift A B H d ∅ = (range H).filter P := by ext; simp [sift,P]
  rw [eq,abs_le]
  constructor <;> linarith

theorem split {A B H d p : ℕ} {s : Finset ℕ} (h : d.Coprime p) :
    (sift A B H d (insert p s)).card + (sift A B H (d*p) s).card = (sift A B H d s).card := by
  let U := sift A B H d s
  have hx : sift A B H d (insert p s) = U.filter fun i => ¬ p ∣ B+A*i := by
    ext; simp only [sift,U,mem_filter,forall_mem_insert]; tauto
  have hy : sift A B H (d*p) s = U.filter fun i => p ∣ B+A*i := by
    ext i
    have he : d*p ∣ B+A*i ↔ d ∣ B+A*i ∧ p ∣ B+A*i :=
      ⟨fun e => ⟨dvd_trans (Nat.dvd_mul_right _ _) e,dvd_trans (Nat.dvd_mul_left _ _) e⟩,
       fun e => h.mul_dvd_of_dvd_of_dvd e.1 e.2⟩
    simp only [sift,U,mem_filter,he]; tauto
  rw [hx,hy,add_comm]
  exact card_filter_add_card_filter_not _

/-- Truncated inclusion-exclusion. The rounding cost has polynomial degree l,
independent of the number of sieving primes. -/
theorem remainder (A B H : ℕ) (s : Finset ℕ) (d l : ℕ) (hd : 0 < d) (ha : d.Coprime A)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p.Coprime A ∧ d.Coprime p) :
    |((sift A B H d s).card:ℝ) - H/(d:ℝ)*den s| ≤
      H/(d:ℝ)*cost s/2^l + ((s.card:ℝ)+1)^l := by
  induction s using Finset.induction_on generalizing d l with
  | empty =>
    simp only [den,cost,prod_empty,mul_one,card_empty,Nat.cast_zero,zero_add,one_pow]
    exact (basic B H hd ha).trans (le_add_of_nonneg_left (by positivity))
  | @insert p s hp ih =>
    obtain ⟨hpp,hpa,hdp⟩ := hs p (mem_insert_self _ _)
    have ht := fun q (hq : q ∈ s) => hs q (mem_insert_of_mem hq)
    have ep : (0:ℝ)<p := by exact_mod_cast hpp.pos
    have ed : (0:ℝ)<d := by exact_mod_cast hd
    cases l with
    | zero =>
      let T := insert p s
      have h0 : 0 ≤ den T := prod_nonneg fun q hq => by
        have : (1:ℝ) ≤ q := by exact_mod_cast (hs q hq).1.one_le
        exact div_nonneg (by linarith) (by positivity)
      have h1 : den T ≤ 1 := by
        apply prod_le_one₀
        · intro q hq
          have : (1:ℝ) ≤ q := by exact_mod_cast (hs q hq).1.one_le
          exact div_nonneg (by linarith) (by positivity)
        · intro q hq
          have : (0:ℝ)<q := by exact_mod_cast (hs q hq).1.pos
          rw [div_le_iff₀ this]; linarith
      have h2 : 1 ≤ cost T := by
        calc
          (1:ℝ) = ∏ _q ∈ T, (1:ℝ) := by simp
          _ ≤ cost T := prod_le_prod₀ (fun _ _ => by norm_num) (fun _ _ => le_add_of_nonneg_right (by positivity))
      have sub : sift A B H d T ⊆ sift A B H d ∅ := by
        intro i hi
        obtain ⟨h,h',_⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨h,h',by simp⟩
      have h3 : ((sift A B H d T).card:ℝ) ≤ (sift A B H d ∅).card := by
        exact_mod_cast card_le_card sub
      have h4 := (abs_le.mp (basic B H hd ha)).2
      have h5 : 0 ≤ (H:ℝ)/d := by positivity
      simp only [pow_zero,div_one]
      rw [abs_le]
      change -(_ * cost T + 1) ≤ ((sift A B H d T).card:ℝ) - _ * den T ∧
        ((sift A B H d T).card:ℝ) - _ * den T ≤ _ * cost T + 1
      constructor <;> nlinarith [show (0:ℝ) ≤ (sift A B H d T).card by positivity]
    | succ l =>
      have h1 := ih d (l+1) hd ha ht
      have h2 := ih (d*p) l (Nat.mul_pos hd hpp.pos) (ha.mul_left hpa) (by
        intro q hq
        obtain ⟨hq',hqA,hdq⟩ := ht q hq
        exact ⟨hq',hqA,hdq.mul_left ((Nat.coprime_primes hpp hq').mpr
          (by rintro rfl; contradiction))⟩)
      have he : ((sift A B H d (insert p s)).card:ℝ) =
          (sift A B H d s).card - ((sift A B H (d*p) s).card:ℝ) :=
        eq_sub_of_add_eq (by exact_mod_cast split (A:=A) (B:=B) (H:=H) (s:=s) hdp)
      rw [he,show den (insert p s) = ((p:ℝ)-1)/p*den s from prod_insert hp,
        show cost (insert p s) = (1+2/(p:ℝ))*cost s from prod_insert hp,
        card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
      rw [Nat.cast_mul] at h2
      have em : H/(d:ℝ)*(((p:ℝ)-1)/p*den s) = H/(d:ℝ)*den s - H/((d:ℝ)*p)*den s := by
        field_simp
      have ec : H/(d:ℝ)*((1+2/(p:ℝ))*cost s)/2^(l+1) =
          H/(d:ℝ)*cost s/2^(l+1) + H/((d:ℝ)*p)*cost s/2^l := by
        rw [pow_succ]; field_simp
      have eb : ((s.card:ℝ)+1)^(l+1) + ((s.card:ℝ)+1)^l ≤ ((s.card:ℝ)+1+1)^(l+1) := by
        rw [pow_succ,pow_succ]
        nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ s.card+1)
          (by linarith : (s.card:ℝ)+1 ≤ s.card+1+1) l]
      rw [em,ec,sub_sub_sub_comm]
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans (by linarith))

end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.remainder
