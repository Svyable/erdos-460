import BinaryWheel

/-! On a binary wheel, shared large offset factors give independent
cofactor fibres. Blocker labels are injective on each local fibre.
These are exact finite statements on the same anchored endpoint. -/
namespace Erdos460.BinaryFibres
open Erdos460.Acquisition Erdos460.BinaryWheel

theorem prime_two : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hz : d ≠ 0 := by
    intro he
    subst d
    simp at hd
  omega

theorem prime_coprime {p x : Nat} (hp : Prime p) (h : ¬ p ∣ x) :
    Nat.Coprime p x := by
  apply (coprime_iff_no_common_prime (by have := hp.1; omega)).mpr
  intro q hq hqp hqx
  rcases hp.2 q hqp with he | he
  · have := hq.1
    omega
  · subst q
    exact h hqx

theorem distinct_prime_coprime {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) : Nat.Coprime p q := by
  apply prime_coprime hp
  intro hd
  rcases hq.2 p hd with he | he
  · have := hp.1
    omega
  · exact hne he

/-- A prime on either offset side is not a prime of the translated mark.
No small-prime assumption is needed for this exclusion. -/
theorem side_prime_not_mark {n a s p : Nat} (ha : 1 < a) (han : a < n)
    (hs : s ≤ 1) (he : Eligible n a) (hp : Prime p)
    (hd : p ∣ a-s) : ¬ p ∣ n-a := by
  intro hm
  have hsum := Nat.dvd_add hd hm
  rw [show a-s+(n-a)=n-s by omega] at hsum
  by_cases hs0 : s = 0
  · subst s
    simp only [Nat.sub_zero] at hsum
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 hm hsum he.1
  · have hs1 : s = 1 := by omega
    rw [hs1] at hsum
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 hm hsum he.2

/-- Wheel-compatible offset factors have complementary anchor support. -/
theorem small_side_owned {n D a s p : Nat} (hw : Wheel n D)
    (ha : 1 < a) (han : a < n) (hs : s ≤ 1) (he : Eligible n a)
    (hp : Prime p) (hpD : p ≤ D) (hd : p ∣ a-s) :
    p ∣ n-(1-s) := by
  have hc := eligible_iff ha han |>.mp he
  rcases hw p hp hpD with h0 | h1
  · by_cases hs0 : s = 0
    · subst s
      simp only [Nat.sub_zero] at hd
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hd h0 hc.1)
    · have hs1 : s = 1 := by omega
      simpa [hs1] using h0
  · by_cases hs0 : s = 0
    · simpa [hs0] using h1
    · have hs1 : s = 1 := by omega
      rw [hs1] at hd
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hd h1 hc.2)

/-- A common blocker q on a common offset-prime fibre must be different
from p. The cofactor gap is a positive multiple of 2q, not just of q. -/
theorem fibre_gap {n D a b s p q u v : Nat} (hw : Wheel n D)
    (hD : 2 ≤ D) (hs : s ≤ 1) (hb : 1 < b) (hba : b < a)
    (han : a < n) (hea : Eligible n a) (heb : Eligible n b)
    (hp : Prime p) (hpD : D < p) (hq : Prime q)
    (haeq : a = s+p*u) (hbeq : b = s+p*v)
    (hqa : q ∣ n-a) (hqb : q ∣ n-b) :
    D < q ∧ q ≠ p ∧ 2*q ∣ u-v ∧ 2*q ≤ u-v := by
  have hqD := (eligible_collision_gap hw hD hba han hea heb hq hqa hqb).1
  have hpa : p ∣ a-s := by
    rw [show a-s=p*u by omega]
    exact Nat.dvd_mul_right p u
  have hne : q ≠ p := by
    intro he
    subst q
    exact side_prime_not_mark (by omega : 1 < a) han hs hea hp hpa hqa
  have hvu : v < u := by
    by_cases hh : v < u
    · exact hh
    · have hle := Nat.mul_le_mul_left p (by omega : u ≤ v)
      omega
  have hgap : a-b=p*(u-v) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hqd := Nat.dvd_sub hqb hqa
  rw [show n-b-(n-a)=a-b by omega,hgap] at hqd
  have hqdiv := (distinct_prime_coprime hq hp hne).dvd_of_dvd_mul_left hqd
  have h2ab : 2 ∣ a-b := by
    have h1 := eligible_odd (by omega : 0 < n) hea
    have h2 := eligible_odd (by omega : 0 < n) heb
    omega
  rw [hgap] at h2ab
  have h2p : Nat.Coprime 2 p := distinct_prime_coprime prime_two hp (by omega)
  have h2q : Nat.Coprime 2 q := distinct_prime_coprime prime_two hq (by omega)
  have h2div := h2p.dvd_of_dvd_mul_left h2ab
  have h2qdiv := h2q.mul_dvd_of_dvd_of_dvd h2div hqdiv
  exact ⟨hqD,hne,h2qdiv,Nat.le_of_dvd (by omega : 0 < u-v) h2qdiv⟩

/-- Independence on a local cofactor slab; applies to all horizons. -/
theorem fibre_independent {n D a b s p u v : Nat} (hw : Wheel n D)
    (hD : 2 ≤ D) (hs : s ≤ 1) (hb : 1 < b) (hba : b < a)
    (han : a < n) (hea : Eligible n a) (heb : Eligible n b)
    (hp : Prime p) (hpD : D < p)
    (haeq : a = s+p*u) (hbeq : b = s+p*v) (hshort : u-v < 2*(D+1)) :
    Nat.Coprime (n-a) (n-b) := by
  apply (coprime_iff_no_common_prime (by omega : 0 < n-a)).mpr
  intro q hq hqa hqb
  have hg := fibre_gap hw hD hs hb hba han hea heb hp hpD hq haeq hbeq hqa hqb
  omega

theorem square_cofactor {D p u a s : Nat} (hpD : D < p)
    (heq : a = s+p*u) (hcut : a < (D+1)*(D+1)) : u ≤ D := by
  by_cases hu : u ≤ D
  · exact hu
  · have hm := Nat.mul_le_mul (by omega : D+1 ≤ p) (by omega : D+1 ≤ u)
    omega

/-- The square band has at most one large prime on either offset side. -/
theorem unique_large_side {D a s p r : Nat}
    (hs : s ≤ 1) (ha : 1 < a) (hcut : a < (D+1)*(D+1))
    (hp : Prime p) (hr : Prime r) (hpD : D < p) (hrD : D < r)
    (hpa : p ∣ a-s) (hra : r ∣ a-s) : p = r := by
  by_cases he : p = r
  · exact he
  · have hpr := (distinct_prime_coprime hp hr he).mul_dvd_of_dvd_of_dvd hpa hra
    have hle := Nat.le_of_dvd (by omega : 0 < a-s) hpr
    have hm := Nat.mul_le_mul (by omega : D+1 ≤ p) (by omega : D+1 ≤ r)
    omega

/-- The support split is exhaustive and gives an exact small cofactor. -/
theorem square_side_split {n D a s : Nat} (hw : Wheel n D)
    (ha : 1 < a) (han : a < n) (he : Eligible n a) (hs : s ≤ 1)
    (hcut : a < (D+1)*(D+1)) :
    (∀ p, Prime p → p ∣ a-s → p ≤ D ∧ p ∣ n-(1-s)) ∨
    (∃ p u, Prime p ∧ D < p ∧ 0 < u ∧ u ≤ D ∧ a = s+p*u ∧
      (∀ r, Prime r → r ∣ u → r ≤ D ∧ r ∣ n-(1-s))) := by
  classical
  by_cases h : ∃ p, Prime p ∧ D < p ∧ p ∣ a-s
  · obtain ⟨p,hp,hpD,u,hu⟩ := h
    have heq : a = s+p*u := by omega
    have huD := square_cofactor hpD heq hcut
    have hu0 : 0 < u := by
      by_cases hz : u = 0
      · simp [hz] at heq
        omega
      · omega
    right
    refine ⟨p,u,hp,hpD,hu0,huD,heq,?_⟩
    intro r hr hru
    have hrD := Nat.le_trans (Nat.le_of_dvd hu0 hru) huD
    have hra : r ∣ a-s := by
      rw [hu]
      exact Nat.dvd_trans hru (Nat.dvd_mul_left u p)
    exact ⟨hrD,small_side_owned hw ha han hs he hr hrD hra⟩
  · left
    intro p hp hpa
    have hpD : p ≤ D := by
      by_cases hle : p ≤ D
      · exact hle
      · exact False.elim (h ⟨p,hp,by omega,hpa⟩)
    exact ⟨hpD,small_side_owned hw ha han hs he hp hpD hpa⟩

/-- A fixed blocker label is injective on a fixed offset-side prime
fibre in the square band, even if none of the rows is selected. -/
theorem blocker_fibre_injective {n D a b s p q : Nat} (hw : Wheel n D)
    (hD : 2 ≤ D) (hs : s ≤ 1) (ha : 1 < a) (hb : 1 < b)
    (han : a < n) (hbn : b < n)
    (hac : a < (D+1)*(D+1)) (hbc : b < (D+1)*(D+1))
    (hea : Eligible n a) (heb : Eligible n b)
    (hp : Prime p) (hpD : D < p) (hq : Prime q)
    (hpa : p ∣ a-s) (hpb : p ∣ b-s)
    (hqa : q ∣ n-a) (hqb : q ∣ n-b) : a = b := by
  obtain ⟨u,hu⟩ := hpa
  obtain ⟨v,hv⟩ := hpb
  have hau : a = s+p*u := by omega
  have hbv : b = s+p*v := by omega
  have huD := square_cofactor hpD hau hac
  have hvD := square_cofactor hpD hbv hbc
  by_cases hab : a = b
  · exact hab
  · by_cases hlt : b < a
    · have hg := fibre_gap hw hD hs hb hlt han hea heb hp hpD hq hau hbv hqa hqb
      omega
    · have hg := fibre_gap hw hD hs ha (by omega : a < b) hbn heb hea hp hpD hq hbv hau hqb hqa
      omega

/-- A fixed large-prime pair (p,r) determines at most one square-band
row. The pair uses the OFFSET and PREDECESSOR, not translated factors. -/
theorem edge_unique {D a b p r : Nat}
    (ha : 1 < a) (hb : 1 < b)
    (hac : a < (D+1)*(D+1)) (hbc : b < (D+1)*(D+1))
    (hp : Prime p) (hr : Prime r) (hpD : D < p) (hrD : D < r)
    (hpa : p ∣ a) (hpb : p ∣ b) (hra : r ∣ a-1) (hrb : r ∣ b-1) :
    a = b := by
  have hne : p ≠ r := by
    intro he
    subst r
    exact consecutive_no_common (by omega : 0 < a) hp hpa hra
  have hcop := distinct_prime_coprime hp hr hne
  by_cases he : a = b
  · exact he
  · by_cases hlt : b < a
    · have hp' := Nat.dvd_sub hpa hpb
      have hr' := Nat.dvd_sub hra hrb
      rw [show a-1-(b-1)=a-b by omega] at hr'
      have hpr := hcop.mul_dvd_of_dvd_of_dvd hp' hr'
      have hle := Nat.le_of_dvd (by omega : 0 < a-b) hpr
      have hm := Nat.mul_le_mul (by omega : D+1 ≤ p) (by omega : D+1 ≤ r)
      omega
    · have hp' := Nat.dvd_sub hpb hpa
      have hr' := Nat.dvd_sub hrb hra
      rw [show b-1-(a-1)=b-a by omega] at hr'
      have hpr := hcop.mul_dvd_of_dvd_of_dvd hp' hr'
      have hle := Nat.le_of_dvd (by omega : 0 < b-a) hpr
      have hm := Nat.mul_le_mul (by omega : D+1 ≤ p) (by omega : D+1 ≤ r)
      omega

/-- Actual chronological rejection gives a positive owner and label
outside the wheel. This connects the arithmetic fibres to greedy. -/
theorem actual_blocker {n D a : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hw : Wheel n D) (hD : 2 ≤ D)
    (_ha : 1 < a) (han : a < n) (he : Eligible n a) (hnsel : ¬ S a) :
    ∃ b q, 1 < b ∧ b < a ∧ S b ∧ Prime q ∧ D < q ∧
      q ∣ n-a ∧ q ∣ n-b := by
  classical
  by_cases hex : ∃ b, b < a ∧ S b ∧ ¬ Nat.Coprime (n-a) (n-b)
  · obtain ⟨b,hba,hbs,hbc⟩ := hex
    have hb : 1 < b := by
      by_cases hb0 : b = 0
      · subst b
        exact False.elim (hbc (by simpa using he.1))
      · by_cases hb1 : b = 1
        · subst b
          exact False.elim (hbc he.2)
        · omega
    by_cases hq : ∃ q, Prime q ∧ q ∣ n-a ∧ q ∣ n-b
    · obtain ⟨q,hqp,hqa,hqb⟩ := hq
      have hqD := (eligible_collision_gap hw hD hba han he
        (selected_eligible h hb hbs) hqp hqa hqb).1
      exact ⟨b,q,hb,hba,hbs,hqp,hqD,hqa,hqb⟩
    · exact False.elim (hbc ((coprime_iff_no_common_prime
        (by omega : 0 < n-a)).mpr (fun q hp hqa hqb => hq ⟨q,hp,hqa,hqb⟩)))
  · exact False.elim (hnsel ((h a).mpr ⟨han,fun b hb hs => by
      by_cases hc : Nat.Coprime (n-a) (n-b)
      · exact hc
      · exact False.elim (hex ⟨b,hb,hs,hc⟩)⟩))

#print axioms prime_two
#print axioms prime_coprime
#print axioms distinct_prime_coprime
#print axioms side_prime_not_mark
#print axioms small_side_owned
#print axioms fibre_gap
#print axioms fibre_independent
#print axioms square_cofactor
#print axioms unique_large_side
#print axioms square_side_split
#print axioms blocker_fibre_injective
#print axioms edge_unique
#print axioms actual_blocker

/-- Prime support of a product is the union of its two supports. -/
theorem prime_dvd_mul {p x y : Nat} (hp : Prime p) (hd : p ∣ x*y) :
    p ∣ x ∨ p ∣ y := by
  by_cases hx : p ∣ x
  · exact Or.inl hx
  · exact Or.inr ((prime_coprime hp hx).dvd_of_dvd_mul_left hd)

def Small (D u : Nat) : Prop := ∀ p, Prime p → p ∣ u → p ≤ D
def Large (D v : Nat) : Prop := ∀ p, Prime p → p ∣ v → D < p

/-- Exact smooth/rough split, with multiplicities, for every positive
integer. This is not restricted to the square band. -/
theorem split_exists (D m : Nat) (hm : 0 < m) :
    ∃ u v, 0 < u ∧ 0 < v ∧ m = u*v ∧ Small D u ∧ Large D v := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst m
      refine ⟨1,1,by decide,by decide,by decide,?_,?_⟩
      · intro p hp hd
        have he := Nat.dvd_one.mp hd
        have := hp.1
        omega
      · intro p hp hd
        have he := Nat.dvd_one.mp hd
        have := hp.1
        omega
    · obtain ⟨p,hp,t,ht⟩ := prime_factor (by omega : 1 < m)
      have hpos : 0 < t := by
        by_cases hz : t = 0
        · simp [hz] at ht
          omega
        · omega
      have hlt : t < m := by
        have hh := Nat.mul_lt_mul_of_pos_right hp.1 hpos
        simp only [Nat.one_mul] at hh
        omega
      obtain ⟨u,v,hu,hv,he,hs,hl⟩ := ih t hlt hpos
      by_cases hpD : p ≤ D
      · refine ⟨p*u,v,Nat.mul_pos (by have := hp.1; omega) hu,hv,?_,?_,hl⟩
        · rw [ht,he,Nat.mul_assoc]
        · intro q hq hqd
          rcases prime_dvd_mul hq hqd with hqp | hqu
          · rcases hp.2 q hqp with h1 | h2
            · have := hq.1
              omega
            · omega
          · exact hs q hq hqu
      · refine ⟨u,p*v,hu,Nat.mul_pos (by have := hp.1; omega) hv,?_,hs,?_⟩
        · rw [ht,he]
          ac_rfl
        · intro q hq hqd
          rcases prime_dvd_mul hq hqd with hqp | hqv
          · rcases hp.2 q hqp with h1 | h2
            · have := hq.1
              omega
            · omega
          · exact hl q hq hqv

theorem split_coprime {D u v : Nat} (hu : 0 < u) (hs : Small D u)
    (hl : Large D v) : Nat.Coprime u v := by
  apply (coprime_iff_no_common_prime hu).mpr
  intro p hp hpu hpv
  have h1 := hs p hp hpu
  have h2 := hl p hp hpv
  omega

theorem split_unique {D u v x y : Nat} (hu : 0 < u) (hx : 0 < x)
    (he : u*v=x*y) (hsu : Small D u) (hlv : Large D v)
    (hsx : Small D x) (hly : Large D y) : u=x ∧ v=y := by
  have hd1 : u ∣ x*y := by rw [← he]; exact Nat.dvd_mul_right u v
  have hd2 : x ∣ u*v := by rw [he]; exact Nat.dvd_mul_right x y
  have h1 := (split_coprime hu hsu hly).dvd_of_dvd_mul_right hd1
  have h2 := (split_coprime hx hsx hlv).dvd_of_dvd_mul_right hd2
  have hu' := Nat.dvd_antisymm h1 h2
  subst x
  exact ⟨rfl,Nat.mul_left_cancel hu he⟩

/-- Actual selected rows have the same unique split; their small
factors are owned by the opposite initial owner. -/
theorem selected_split {n D a s : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hw : Wheel n D) (ha : 1 < a) (hs : s ≤ 1)
    (hsel : S a) :
    ∃ u v, 0 < u ∧ 0 < v ∧ a-s = u*v ∧ Small D u ∧ Large D v ∧
      (∀ p, Prime p → p ∣ u → p ∣ n-(1-s)) := by
  obtain ⟨u,v,hu,hv,he,hsu,hlv⟩ := split_exists D (a-s) (by omega)
  have han := ((h a).mp hsel).1
  have hel := selected_eligible h ha hsel
  refine ⟨u,v,hu,hv,he,hsu,hlv,?_⟩
  intro p hp hpu
  have hpa : p ∣ a-s := by
    rw [he]
    exact Nat.dvd_trans hpu (Nat.dvd_mul_right u v)
  exact small_side_owned hw ha han hs hel hp (hsu p hp hpu) hpa

theorem wheel_mark_prime_large {n D a q : Nat} (hw : Wheel n D)
    (he : Eligible n a) (hq : Prime q) (hd : q ∣ n-a) : D < q := by
  by_cases hle : q ≤ D
  · rcases hw q hq hle with h0 | h1
    · exact False.elim (Nat.not_coprime_of_dvd_of_dvd hq.1 hd h0 he.1)
    · exact False.elim (Nat.not_coprime_of_dvd_of_dvd hq.1 hd h1 he.2)
  · omega

theorem coprime_prime_prod {p : Nat} {L : List Nat} (hp : Prime p)
    (h : ∀ q ∈ L, Prime q ∧ p ≠ q) : Nat.Coprime p L.prod := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have hq := h q (by simp)
    rw [List.prod_cons]
    apply Nat.Coprime.mul_right (distinct_prime_coprime hp hq.1 hq.2)
    exact ih (fun r hr => h r (by simp [hr]))

theorem prime_prod_dvd {M : Nat} {L : List Nat} (hn : L.Nodup)
    (h : ∀ q ∈ L, Prime q ∧ q ∣ M) : L.prod ∣ M := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    obtain ⟨hp,hpd⟩ := h p (by simp)
    have hc : Nat.Coprime p L.prod := coprime_prime_prod hp
      (fun q hq => ⟨(h q (by simp [hq])).1,fun he => hnot (by simpa [he] using hq)⟩)
    rw [List.prod_cons]
    exact hc.mul_dvd_of_dvd_of_dvd hpd (ih hnd (fun q hq => h q (by simp [hq])))

theorem pow_length_le_prod {D : Nat} {L : List Nat}
    (h : ∀ q ∈ L, D+1 ≤ q) : (D+1)^L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h1 := h p (by simp)
    have h2 := ih (fun q hq => h q (by simp [hq]))
    simp only [List.length_cons,List.prod_cons,Nat.pow_succ]
    rw [Nat.mul_comm ((D+1)^L.length) (D+1)]
    exact Nat.mul_le_mul h1 h2

/-- Row format: (offset, chosen blocker prime). The hypotheses retain
actual eligibility, a common offset-side prime, and the chosen owner. -/
def FibreRow (n D s p b : Nat) (row : Nat × Nat) : Prop :=
  1 < row.1 ∧ row.1 < n ∧ row.1 < (D+1)*(D+1) ∧
  Eligible n row.1 ∧ p ∣ row.1-s ∧ b < row.1 ∧
  Prime row.2 ∧ row.2 ∣ n-row.1 ∧ row.2 ∣ n-b

theorem fibre_labels_nodup {n D s p b : Nat} {L : List (Nat × Nat)}
    (hw : Wheel n D) (hD : 2 ≤ D) (hs : s ≤ 1)
    (hp : Prime p) (hpD : D < p)
    (hn : (L.map Prod.fst).Nodup)
    (h : ∀ r ∈ L, FibreRow n D s p b r) : (L.map Prod.snd).Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := h x (by simp)
    simp only [List.map_cons,List.nodup_cons] at hn ⊢
    refine ⟨?_,ih hn.2 (fun r hr => h r (by simp [hr]))⟩
    intro hmem
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hmem
    have hy' := h y (by simp [hy])
    have heq := blocker_fibre_injective hw hD hs hx.1 hy'.1
      hx.2.1 hy'.2.1 hx.2.2.1 hy'.2.2.1 hx.2.2.2.1 hy'.2.2.2.1
      hp hpD hx.2.2.2.2.2.2.1 hx.2.2.2.2.1 hy'.2.2.2.2.1
      hx.2.2.2.2.2.2.2.1 (by rw [← he]; exact hy'.2.2.2.2.2.2.2.1)
    exact hn.1 (List.mem_map.mpr ⟨y,hy,heq.symm⟩)

/-- Height tariff for one actual owner and one large-prime coordinate.
Each distinct row consumes a DIFFERENT prime factor of the owner mark. -/
theorem fibre_owner_capacity {n D s p b : Nat} {S : Nat → Prop}
    {L : List (Nat × Nat)}
    (hgreedy : Greedy n S) (hb : S b)
    (hw : Wheel n D) (hD : 2 ≤ D) (hs : s ≤ 1)
    (hp : Prime p) (hpD : D < p)
    (hn : (L.map Prod.fst).Nodup)
    (h : ∀ r ∈ L, FibreRow n D s p b r) :
    (L.map Prod.snd).prod ∣ n-b ∧ (D+1)^L.length ≤ n-b := by
  have hnd := fibre_labels_nodup hw hD hs hp hpD hn h
  have hprod : (L.map Prod.snd).prod ∣ n-b := by
    apply prime_prod_dvd hnd
    intro q hq
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hq
    have hr' := h r hr
    rw [← he]
    exact ⟨hr'.2.2.2.2.2.2.1,hr'.2.2.2.2.2.2.2.2⟩
  refine ⟨hprod,?_⟩
  have hle : (D+1)^(L.map Prod.snd).length ≤ (L.map Prod.snd).prod := by
    apply pow_length_le_prod
    intro q hq
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hq
    have hr' := h r hr
    have hg := wheel_mark_prime_large hw hr'.2.2.2.1
      hr'.2.2.2.2.2.2.1 hr'.2.2.2.2.2.2.2.1
    omega
  rw [List.length_map] at hle
  have hbn := ((hgreedy b).mp hb).1
  exact Nat.le_trans hle (Nat.le_of_dvd (by omega : 0 < n-b) hprod)

/-- Sharp genuine collision at the first allowed cofactor gap 2q. -/
theorem sharp_fibre_fixture {S : Nat → Prop} (h : Greedy 38 S) :
    S 3 ∧ ¬ S 33 ∧ Eligible 38 3 ∧ Eligible 38 33 ∧
      3 ∣ 3 ∧ 3 ∣ 33 ∧ 5 ∣ 38-3 ∧ 5 ∣ 38-33 ∧
      33/3-3/3 = 2*5 := by
  have hs : S 3 := (wheel_exact h (wheel_two 38 (by decide)) (by decide)
    (by decide) (by decide) (by decide)).mpr ⟨by decide,by decide⟩
  refine ⟨hs,?_,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    by decide,by decide,by decide,by decide,by decide⟩
  intro ht
  have hc := greedy_pairwise h hs ht (by decide : (3:Nat) ≠ 33)
  exact (by decide : ¬ Nat.Coprime (38-3) (38-33)) hc

#print axioms prime_dvd_mul
#print axioms split_exists
#print axioms split_coprime
#print axioms split_unique
#print axioms selected_split
#print axioms wheel_mark_prime_large
#print axioms coprime_prime_prod
#print axioms prime_prod_dvd
#print axioms pow_length_le_prod
#print axioms fibre_labels_nodup
#print axioms fibre_owner_capacity
#print axioms sharp_fibre_fixture

/-- A rejected double-large edge has an actual earlier owner. The blocker
prime is neither of its two large offset-side coordinates. -/
theorem rejected_edge {n D a p r : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hw : Wheel n D) (hD : 2 ≤ D)
    (ha : 1 < a) (han : a < n) (he : Eligible n a) (hnsel : ¬ S a)
    (hp : Prime p) (hr : Prime r) (hpa : p ∣ a) (hra : r ∣ a-1) :
    ∃ b q, 1 < b ∧ b < a ∧ S b ∧ Prime q ∧ D < q ∧
      q ≠ p ∧ q ≠ r ∧ q ∣ n-a ∧ q ∣ n-b := by
  obtain ⟨b,q,hb,hba,hbs,hq,hqD,hqa,hqb⟩ :=
    actual_blocker h hw hD ha han he hnsel
  refine ⟨b,q,hb,hba,hbs,hq,hqD,?_,?_,hqa,hqb⟩
  · intro heq
    subst q
    exact side_prime_not_mark ha han (by decide : 0 ≤ 1) he hp
      (by simpa using hpa) hqa
  · intro heq
    subst q
    exact side_prime_not_mark ha han (by decide : 1 ≤ 1) he hr hra hqa

/-- Every blocker colour is a matching on the two-coordinate graph. -/
theorem same_label_matching {n D a b p p' r r' q : Nat}
    (hw : Wheel n D) (hD : 2 ≤ D)
    (ha : 1 < a) (hb : 1 < b) (han : a < n) (hbn : b < n)
    (hac : a < (D+1)*(D+1)) (hbc : b < (D+1)*(D+1))
    (hea : Eligible n a) (heb : Eligible n b) (hne : a ≠ b)
    (hp : Prime p) (hr : Prime r) (hq : Prime q)
    (hpD : D < p) (hrD : D < r)
    (hpa : p ∣ a) (hpb : p' ∣ b) (hra : r ∣ a-1) (hrb : r' ∣ b-1)
    (hqa : q ∣ n-a) (hqb : q ∣ n-b) : p ≠ p' ∧ r ≠ r' := by
  constructor
  · intro he
    subst p'
    exact hne (blocker_fibre_injective hw hD (by decide : 0 ≤ 1)
      ha hb han hbn hac hbc hea heb hp hpD hq
      (by simpa using hpa) (by simpa using hpb) hqa hqb)
  · intro he
    subst r'
    exact hne (blocker_fibre_injective hw hD (by decide : 1 ≤ 1)
      ha hb han hbn hac hbc hea heb hr hrD hq hra hrb hqa hqb)

theorem wheel_ten {n D : Nat} (hD : D ≤ 10)
    (h2 : 2 ∣ n ∨ 2 ∣ n-1) (h3 : 3 ∣ n ∨ 3 ∣ n-1)
    (h5 : 5 ∣ n ∨ 5 ∣ n-1) (h7 : 7 ∣ n ∨ 7 ∣ n-1) : Wheel n D := by
  intro p hp hpD
  have hcases : p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨
      p=7 ∨ p=8 ∨ p=9 ∨ p=10 := by have := hp.1; omega
  rcases hcases with he|he|he|he|he|he|he|he|he
  · simpa [he] using h2
  · simpa [he] using h3
  · subst p
    rcases hp.2 2 (by decide) with h|h <;> omega
  · simpa [he] using h5
  · subst p
    rcases hp.2 2 (by decide) with h|h <;> omega
  · simpa [he] using h7
  · subst p
    rcases hp.2 2 (by decide) with h|h <;> omega
  · subst p
    rcases hp.2 3 (by decide) with h|h <;> omega
  · subst p
    rcases hp.2 2 (by decide) with h|h <;> omega

theorem wheel_385 : Wheel 385 11 := by
  intro p hp hD
  by_cases ht : p ≤ 10
  · exact wheel_ten (n:=385) (D:=10) (by decide) (by decide) (by decide)
      (by decide) (by decide) p hp ht
  · have he : p=11 := by omega
    subst p
    decide

/-- One actual label can cover two edges, so global single-use is false.
Its two coordinates are distinct, exactly as the matching law permits. -/
theorem matching_fixture {S : Nat → Prop} (h : Greedy 385 S) :
    S 24 ∧ ¬ S 62 ∧ ¬ S 138 ∧ Eligible 385 62 ∧ Eligible 385 138 ∧
    19 ∣ 385-24 ∧ 19 ∣ 385-62 ∧ 19 ∣ 385-138 ∧
    31 ∣ 62 ∧ 61 ∣ 62-1 ∧ 23 ∣ 138 ∧ 137 ∣ 138-1 := by
  have hs : S 24 := (wheel_exact h wheel_385 (by decide)
    (by decide) (by decide) (by decide)).mpr ⟨by decide,by decide⟩
  refine ⟨hs,?_,?_,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · intro ht
    exact (by decide : ¬ Nat.Coprime (385-24) (385-62))
      (greedy_pairwise h hs ht (by decide : (24:Nat) ≠ 62))
  · intro ht
    exact (by decide : ¬ Nat.Coprime (385-24) (385-138))
      (greedy_pairwise h hs ht (by decide : (24:Nat) ≠ 138))

/-- A single actual owner may cover two rows on the SAME fibre, but
must spend different labels. This prevents strengthening to one row
per owner, rather than one row per owner-label. -/
theorem owner_capacity_fixture {S : Nat → Prop} (h : Greedy 6861 S) :
    S 10 ∧ ¬ S 44 ∧ ¬ S 88 ∧ Eligible 6861 44 ∧ Eligible 6861 88 ∧
    11 ∣ 44 ∧ 11 ∣ 88 ∧ 17 ∣ 6861-10 ∧ 17 ∣ 6861-44 ∧
    13 ∣ 6861-10 ∧ 13 ∣ 6861-88 := by
  have hw : Wheel 6861 10 := wheel_ten (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hs : S 10 := (wheel_exact h hw (by decide) (by decide)
    (by decide) (by decide)).mpr ⟨by decide,by decide⟩
  refine ⟨hs,?_,?_,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    by decide,by decide,by decide,by decide,by decide,by decide⟩
  · intro ht
    exact (by decide : ¬ Nat.Coprime (6861-10) (6861-44))
      (greedy_pairwise h hs ht (by decide : (10:Nat) ≠ 44))
  · intro ht
    exact (by decide : ¬ Nat.Coprime (6861-10) (6861-88))
      (greedy_pairwise h hs ht (by decide : (10:Nat) ≠ 88))

#print axioms rejected_edge
#print axioms same_label_matching
#print axioms wheel_ten
#print axioms wheel_385
#print axioms matching_fixture
#print axioms owner_capacity_fixture

/-- An arbitrary-height row whose cofactor lies in a fixed local slab.
The width is independent of the endpoint and of the offset scale. -/
structure SlabRow (n D s p b L : Nat) (row : Nat × Nat) : Prop where
  positive : 1 < row.1
  inside : row.1 < n
  eligible : Eligible n row.1
  cofactor : ∃ u, L ≤ u ∧ u < L+2*(D+1) ∧ row.1 = s+p*u
  earlier : b < row.1
  prime : Prime row.2
  hit : row.2 ∣ n-row.1
  owner : row.2 ∣ n-b

/-- Same label, same offset-side prime, same local slab: same offset.
Unlike the square-band lemma, no bound on a or b in terms of D is
required. -/
theorem slab_label_injective {n D s p b L : Nat} {x y : Nat × Nat}
    (hw : Wheel n D) (hD : 2 ≤ D) (hs : s ≤ 1)
    (hp : Prime p) (hpD : D < p)
    (hx : SlabRow n D s p b L x) (hy : SlabRow n D s p b L y)
    (hq : x.2 = y.2) : x.1 = y.1 := by
  obtain ⟨u,hu0,hu1,hu⟩ := hx.cofactor
  obtain ⟨v,hv0,hv1,hv⟩ := hy.cofactor
  have hyq : x.2 ∣ n-y.1 := by rw [hq]; exact hy.hit
  by_cases he : x.1 = y.1
  · exact he
  · by_cases hlt : y.1 < x.1
    · have hg := fibre_gap hw hD hs hy.positive hlt hx.inside
        hx.eligible hy.eligible hp hpD hx.prime hu hv hx.hit hyq
      omega
    · have hg := fibre_gap hw hD hs hx.positive (by omega : x.1 < y.1)
        hy.inside hy.eligible hx.eligible hp hpD hx.prime hv hu hyq hx.hit
      omega

theorem slab_labels_nodup {n D s p b L : Nat} {R : List (Nat × Nat)}
    (hw : Wheel n D) (hD : 2 ≤ D) (hs : s ≤ 1)
    (hp : Prime p) (hpD : D < p)
    (hn : (R.map Prod.fst).Nodup)
    (h : ∀ r ∈ R, SlabRow n D s p b L r) : (R.map Prod.snd).Nodup := by
  induction R with
  | nil => simp
  | cons x R ih =>
    have hx := h x (by simp)
    simp only [List.map_cons,List.nodup_cons] at hn ⊢
    refine ⟨?_,ih hn.2 (fun r hr => h r (by simp [hr]))⟩
    intro hmem
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hmem
    have hy' := h y (by simp [hy])
    have heq := slab_label_injective hw hD hs hp hpD hx hy' he.symm
    exact hn.1 (List.mem_map.mpr ⟨y,hy,heq.symm⟩)

/-- The full-height version of the local degree/height tariff.
One owner must spend a different prime for each row in a given slab. -/
theorem slab_owner_capacity {n D s p b L : Nat} {S : Nat → Prop}
    {R : List (Nat × Nat)}
    (hgreedy : Greedy n S) (hb : S b)
    (hw : Wheel n D) (hD : 2 ≤ D) (hs : s ≤ 1)
    (hp : Prime p) (hpD : D < p)
    (hn : (R.map Prod.fst).Nodup)
    (h : ∀ r ∈ R, SlabRow n D s p b L r) :
    (R.map Prod.snd).prod ∣ n-b ∧ (D+1)^R.length ≤ n-b := by
  have hnd := slab_labels_nodup hw hD hs hp hpD hn h
  have hprod : (R.map Prod.snd).prod ∣ n-b := by
    apply prime_prod_dvd hnd
    intro q hq
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hq
    have hr' := h r hr
    rw [← he]
    exact ⟨hr'.prime,hr'.owner⟩
  refine ⟨hprod,?_⟩
  have hle : (D+1)^(R.map Prod.snd).length ≤ (R.map Prod.snd).prod := by
    apply pow_length_le_prod
    intro q hq
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hq
    have hr' := h r hr
    have hg := wheel_mark_prime_large hw hr'.eligible hr'.prime hr'.hit
    omega
  rw [List.length_map] at hle
  have hbn := ((hgreedy b).mp hb).1
  exact Nat.le_trans hle (Nat.le_of_dvd (by omega : 0 < n-b) hprod)

/-- An arbitrary-height two-coordinate collision is a multiple of
the coordinate product. Parallel edges may occur only at this spacing. -/
theorem parallel_edge_gap {a b p r : Nat} (hb : 1 < b) (hba : b < a)
    (hp : Prime p) (hr : Prime r)
    (hpa : p ∣ a) (hpb : p ∣ b) (hra : r ∣ a-1) (hrb : r ∣ b-1) :
    p*r ∣ a-b ∧ p*r ≤ a-b := by
  have hne : p ≠ r := by
    intro he
    subst r
    exact consecutive_no_common (by omega : 0 < a) hp hpa hra
  have hp' := Nat.dvd_sub hpa hpb
  have hr' := Nat.dvd_sub hra hrb
  rw [show a-1-(b-1)=a-b by omega] at hr'
  have hd := (distinct_prime_coprime hp hr hne).mul_dvd_of_dvd_of_dvd hp' hr'
  exact ⟨hd,Nat.le_of_dvd (by omega : 0 < a-b) hd⟩

#print axioms slab_label_injective
#print axioms slab_labels_nodup
#print axioms slab_owner_capacity
#print axioms parallel_edge_gap

end Erdos460.BinaryFibres
