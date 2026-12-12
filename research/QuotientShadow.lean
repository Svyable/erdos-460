import OwnerWall

namespace Erdos460.QuotientShadow

open Erdos460.OwnerWall

/-- A factor of a later accepted mark is unreserved at every earlier step. -/
theorem factor_unreserved {n a d : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (ha : 0 < a) (han : a < n) (hB : B a)
    (hd : d ∣ n-a) :
    Nat.Coprime d n ∧
      ∀ b, 0 < b → b < a → B b → Nat.Coprime d (n-b) := by
  have h := (hg a ha han).mp hB
  exact ⟨h.1.coprime_dvd_left hd,
    fun b hb hba hbb => (h.2 b hb hba hbb).coprime_dvd_left hd⟩

/-- A previous positive multiple of a factor of an accepted mark is rejected. -/
theorem earlier_multiple_rejected {n a d r : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (ha : 0 < a) (han : a < n) (hB : B a)
    (hd : 1 < d) (hda : d ∣ n-a)
    (hr : 0 < r) (hra : r < a) (hdr : d ∣ n-r) : ¬ B r := by
  intro h
  have hc := (factor_unreserved hg ha han hB hda).2 r hr hra h
  have hone := common_one hc (Nat.dvd_refl d) hdr
  omega

/-- Quotient-coordinate witness, with the actual earlier owner retained.
The quotient, not the removed factor, is responsible for the rejection. -/
theorem quotient_witness {n a d r k : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (ha : 0 < a) (han : a < n) (hB : B a)
    (hd : 1 < d) (hda : d ∣ n-a)
    (hr : 0 < r) (hra : r < a) (hk : d*k = n-r) :
    ∃ b q, b < r ∧ (b = 0 ∨ B b) ∧ 1 < q ∧ q ≤ r-b ∧
      q ∣ k ∧ q ∣ n-b ∧ Nat.Coprime q d := by
  have hfree := factor_unreserved hg ha han hB hda
  have hdiv : d ∣ n-r := ⟨k,hk.symm⟩
  have hrej := earlier_multiple_rejected hg ha han hB hd hda hr hra hdiv
  have hbad : ∃ b, b < r ∧ (b=0 ∨ B b) ∧ ¬ Nat.Coprime k (n-b) := by
    by_cases hc : Nat.Coprime k n
    · by_cases he : ∃ b, 0 < b ∧ b < r ∧ B b ∧ ¬ Nat.Coprime k (n-b)
      · obtain ⟨b,hb,hbr,hbb,hno⟩ := he
        exact ⟨b,hbr,Or.inr hbb,hno⟩
      · exfalso
        apply hrej
        apply (hg r hr (by omega)).mpr
        constructor
        · rw [← hk]
          exact hfree.1.mul_left hc
        · intro b hb hbr hbb
          have hc' : Nat.Coprime k (n-b) := by
            by_cases h : Nat.Coprime k (n-b)
            · exact h
            · exact False.elim (he ⟨b,hb,hbr,hbb,h⟩)
          rw [← hk]
          exact (hfree.2 b hb (by omega) hbb).mul_left hc'
    · exact ⟨0,hr,Or.inl rfl,by simpa using hc⟩
  obtain ⟨b,hbr,hb,hno⟩ := hbad
  let q := Nat.gcd k (n-b)
  have hqk : q ∣ k := Nat.gcd_dvd_left _ _
  have hqb : q ∣ n-b := Nat.gcd_dvd_right _ _
  have hqp : 0 < q := Nat.gcd_pos_of_pos_right _ (by omega)
  have hqne : q ≠ 1 := hno
  have hqnr : q ∣ n-r := by
    rw [← hk]
    exact Nat.dvd_trans hqk (Nat.dvd_mul_left k d)
  have hqdiff : q ∣ r-b := by
    have hh := Nat.dvd_sub hqb hqnr
    rwa [show n-b-(n-r)=r-b by omega] at hh
  have hdc : Nat.Coprime d (n-b) := by
    rcases hb with rfl | hb'
    · simpa using hfree.1
    · by_cases hz : b=0
      · simpa [hz] using hfree.1
      · exact hfree.2 b (by omega) (by omega) hb'
  exact ⟨b,q,hbr,hb,by omega,Nat.le_of_dvd (by omega) hqdiff,
    hqk,hqb,(hdc.coprime_dvd_right hqb).symm⟩

/-- Each earlier multiple of an owned factor has a cofactor with a nonunit
divisor at most its offset. The stronger theorem above retains the owner. -/
theorem quotient_not_rough {n a d r k : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (ha : 0 < a) (han : a < n) (hB : B a)
    (hd : 1 < d) (hda : d ∣ n-a)
    (hr : 0 < r) (hra : r < a) (hk : d*k = n-r) :
    ∃ q, 1 < q ∧ q ≤ r ∧ q ∣ k ∧ Nat.Coprime q d := by
  obtain ⟨b,q,hbr,hb,hq,hqr,hqk,hqb,hcop⟩ :=
    quotient_witness hg ha han hB hd hda hr hra hk
  exact ⟨q,hq,by omega,hqk,hcop⟩

/-- Core-only prime specification, equivalent to the usual divisor definition. -/
def PrimeLike (k : Nat) : Prop :=
  1 < k ∧ ∀ q, q ∣ k → q = 1 ∨ q = k

/-- Every quotient of a strict-middle multiple of a factor <= D lies
at or above D. This is the scale that makes prime cofactors impossible. -/
theorem quotient_ge_cutoff {n D d r k : Nat}
    (hN : D*D < n) (hd : d ≤ D) (hr : r < D) (hk : d*k = n-r) :
    D ≤ k := by
  by_cases h : D ≤ k
  · exact h
  have hmul : d*k ≤ D*(D-1) := Nat.mul_le_mul hd (by omega)
  rw [Nat.mul_sub_left_distrib] at hmul
  have hsub : D ≤ D*D := by
    have hh := Nat.mul_le_mul_left D (show 1 ≤ D by omega)
    simpa using hh
  omega

/-- PRIME-FREE QUOTIENT SHADOW. Applies to every divisor d of the owner
mark, not only to prime d. The entire open quotient interval is prime-free. -/
theorem prime_free_shadow {n D a d k : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (hN : D*D < n) (ha : 0 < a) (haD : a ≤ D)
    (hB : B a) (hd : 1 < d) (hdD : d ≤ D) (hda : d ∣ n-a)
    (hlo : n-a < d*k) (hhi : d*k < n) : ¬ PrimeLike k := by
  have hD : D ≤ D*D := by
    have hh := Nat.mul_le_mul_left D (show 1 ≤ D by omega)
    simpa using hh
  have han : a < n := by omega
  let r := n-d*k
  have hr : 0 < r := by omega
  have hra : r < a := by omega
  have hk : d*k = n-r := by omega
  have hge := quotient_ge_cutoff hN hdD (by omega : r < D) hk
  obtain ⟨q,hq,hqr,hqd,hcop⟩ :=
    quotient_not_rough hg ha han hB hd hda hr hra hk
  intro hp
  rcases hp.2 q hqd with h | h <;> omega

/-- Distinct factors <= D have disjoint, ordered reciprocal quotient
windows, even across DIFFERENT owners. No assumption of prime independence. -/
theorem shadows_ordered {n D d e x y : Nat}
    (hN : D*D < n) (hde : d < e) (he : e ≤ D)
    (hxlo : n-D < d*x) (_hxhi : d*x < n)
    (_hylo : n-D < e*y) (hyhi : e*y < n) : y < x := by
  have hD : D ≤ D*D := by
    have hh := Nat.mul_le_mul_left D (show 1 ≤ D by omega)
    simpa using hh
  have hxD : D ≤ x := by
    by_cases h : D ≤ x
    · exact h
    have hmul : d*x ≤ D*(D-1) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_sub_left_distrib] at hmul
    omega
  by_cases h : y < x
  · exact h
  have h1 : (d+1)*x ≤ e*y := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- The first positive hit of an owned divisor is never at residue zero. -/
theorem first_residue_positive {n a d : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (ha : 0 < a) (han : a < n) (hB : B a)
    (hd : 1 < d) (hda : d ∣ n-a) : 0 < n % d := by
  have hcop := (factor_unreserved hg ha han hB hda).1
  by_cases h : n%d=0
  · have hone := common_one hcop (Nat.dvd_refl d) (Nat.dvd_of_mod_eq_zero h)
    omega
  · omega

/-- The integer quotient at the very first hit must already have a
smaller divisor if the factor is acquired late. -/
theorem delayed_first_quotient {n a d : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (ha : 0 < a) (han : a < n) (hB : B a)
    (hd : 1 < d) (hda : d ∣ n-a) (hdelay : d < a) :
    ∃ q, 1 < q ∧ q ≤ n%d ∧ q ∣ n/d ∧ Nat.Coprime q d := by
  have hr := first_residue_positive hg ha han hB hd hda
  have hlt := Nat.mod_lt n (by omega : 0 < d)
  have he := Nat.mod_add_div n d
  have hk : d*(n/d) = n-n%d := by omega
  exact quotient_not_rough hg ha han hB hd hda hr (by omega) hk

/-- If a factor is acquired after J of its multiples, all J preceding
quotients are consecutive nonprimes, each with a genuine earlier blocker. -/
theorem consecutive_shadow {n D a d m J : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (hN : D*D < n) (ha : 0 < a) (haD : a ≤ D)
    (hB : B a) (hd : 1 < d) (hdD : d ≤ D)
    (hm : d*m = n-a) (hJ : d*J < a) :
    ∀ j, 0 < j → j ≤ J →
      ¬ PrimeLike (m+j) ∧
      ∃ b q, b < a-d*j ∧ (b=0 ∨ B b) ∧
        1 < q ∧ q ≤ a-d*j-b ∧ q ∣ m+j ∧ q ∣ n-b ∧ Nat.Coprime q d := by
  intro j hj hjJ
  have hD : D ≤ D*D := by
    have hh := Nat.mul_le_mul_left D (show 1 ≤ D by omega)
    simpa using hh
  have han : a < n := by omega
  have hda : d ∣ n-a := ⟨m,hm.symm⟩
  have hjle := Nat.mul_le_mul_left d hjJ
  have hjpos := Nat.mul_pos (show 0 < d by omega) hj
  have hk : d*(m+j) = n-(a-d*j) := by
    rw [Nat.mul_add]
    omega
  refine ⟨prime_free_shadow hg hN ha haD hB hd hdD hda (by omega) (by omega), ?_⟩
  exact quotient_witness hg ha han hB hd hda (by omega) (by omega) hk

/-- Contrapositive in a form usable with a genuine prime-gap estimate:
a prime quotient near the top imposes a deadline on acquisition. -/
theorem prime_quotient_deadline {n D a d k : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (hN : D*D < n) (ha : 0 < a) (haD : a ≤ D)
    (hB : B a) (hd : 1 < d) (hdD : d ≤ D) (hda : d ∣ n-a)
    (hhi : d*k < n) (hp : PrimeLike k) : a ≤ n-d*k := by
  by_cases h : a ≤ n-d*k
  · exact h
  have hD : D ≤ D*D := by
    have hh := Nat.mul_le_mul_left D (show 1 ≤ D by omega)
    simpa using hh
  exact False.elim (prime_free_shadow (k := k) hg hN ha haD hB hd hdD hda
    (by omega) hhi hp)

/-- A rough quotient is also a deadline; this is strictly stronger than
requiring a prime. The threshold is its actual candidate offset. -/
theorem rough_quotient_deadline {n a d k : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (ha : 0 < a) (han : a < n)
    (hB : B a) (hd : 1 < d) (hda : d ∣ n-a)
    (hhi : d*k < n)
    (hrough : ∀ q, 1 < q → q ∣ k → n-d*k < q) :
    a ≤ n-d*k := by
  by_cases h : a ≤ n-d*k
  · exact h
  obtain ⟨q,hq,hqr,hqk,_⟩ := quotient_not_rough hg ha han hB hd hda
    (r := n-d*k) (k := k) (by omega) (by omega) (by omega)
  have := hrough q hq hqk
  omega

/-- An exact certificate for no collision in the collection of quotient
shadows indexed by a factor and a predecessor number. -/
theorem shadow_index_injective {n D a b d e m l i j : Nat}
    (hN : D*D < n) (haD : a ≤ D) (hbD : b ≤ D)
    (hd : 0 < d) (he : 0 < e) (hdD : d ≤ D) (heD : e ≤ D)
    (hm : d*m = n-a) (hl : e*l = n-b)
    (hi : 0 < i) (hj : 0 < j) (hia : d*i < a) (hjb : e*j < b)
    (heq : m+i = l+j) :
    d=e ∧ a-d*i = b-e*j := by
  have hD : D ≤ D*D := by
    have hh := Nat.mul_le_mul_left D (show 1 ≤ D by omega)
    simpa using hh
  have han : a < n := by omega
  have hbn : b < n := by omega
  have hpx := Nat.mul_pos hd hi
  have hpy := Nat.mul_pos he hj
  have hx : d*(m+i)=n-(a-d*i) := by
    rw [Nat.mul_add]
    omega
  have hy : e*(l+j)=n-(b-e*j) := by
    rw [Nat.mul_add]
    omega
  have hde : d=e := by
    by_cases h : d < e
    · have hlt := shadows_ordered hN h heD (by omega : n-D < d*(m+i))
        (by omega : d*(m+i)<n) (by omega : n-D < e*(l+j))
        (by omega : e*(l+j)<n)
      omega
    by_cases h' : e<d
    · have hlt := shadows_ordered hN h' hdD (by omega : n-D < e*(l+j))
        (by omega : e*(l+j)<n) (by omega : n-D < d*(m+i))
        (by omega : d*(m+i)<n)
      omega
    omega
  subst e
  rw [heq] at hx
  exact ⟨rfl,by omega⟩

/-- A nonunit factor, not necessarily prime, has at most one actual owner. -/
theorem owned_factor_unique {n a b d : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (ha : 0<a) (hb : 0<b) (han : a<n) (hbn : b<n)
    (hBa : B a) (hBb : B b) (hd : 1<d)
    (hda : d ∣ n-a) (hdb : d ∣ n-b) : a=b := by
  by_cases h : a<b
  · have hcop := (factor_unreserved hg hb hbn hBb hdb).2 a ha h hBa
    have := common_one hcop (Nat.dvd_refl d) hda
    omega
  by_cases h' : b<a
  · have hcop := (factor_unreserved hg ha han hBa hda).2 b hb h' hBb
    have := common_one hcop (Nat.dvd_refl d) hdb
    omega
  omega

/-- Enumerate all earlier integer quotients of a selected factor. -/
def quotientBlock (n a d : Nat) : List Nat :=
  (List.range ((a-1)/d)).map (fun i => (n-a)/d+i+1)

def shadowPool (n : Nat) (L : List (Nat × Nat)) : List Nat :=
  L.flatMap (fun t => quotientBlock n t.1 t.2)

def ValidFactor (n D : Nat) (B : Nat → Prop) (t : Nat × Nat) : Prop :=
  0<t.1 ∧ t.1≤D ∧ B t.1 ∧ 1<t.2 ∧ t.2≤D ∧ t.2 ∣ n-t.1

theorem block_nodup (n a d : Nat) : (quotientBlock n a d).Nodup := by
  unfold quotientBlock List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun {x y} h => by intro he; apply h; omega) List.nodup_range

theorem block_mem_spec {n a d k : Nat} (hd : 0<d) (hda : d ∣ n-a)
    (hk : k ∈ quotientBlock n a d) :
    ∃ j, 0<j ∧ d*j<a ∧ k=(n-a)/d+j ∧ d*((n-a)/d)=n-a := by
  obtain ⟨i,hi,hie⟩ := List.mem_map.mp hk
  have hlt := List.mem_range.mp hi
  have hle : i+1≤(a-1)/d := by omega
  have hmul := (Nat.le_div_iff_mul_le hd).mp hle
  rw [Nat.mul_comm (i+1) d] at hmul
  have hapos : 0<a := by
    have hh := Nat.mul_pos hd (show 0<i+1 by omega)
    omega
  refine ⟨i+1,by omega,by omega,by omega,?_⟩
  rw [Nat.mul_comm]
  exact Nat.div_mul_cancel hda

theorem distinct_blocks_disjoint {n D : Nat} {B : Nat → Prop} {u v : Nat × Nat}
    (hg : Greedy n B) (hN : D*D<n) (hu : ValidFactor n D B u)
    (hv : ValidFactor n D B v) (hne : u≠v)
    {k : Nat} (hku : k ∈ quotientBlock n u.1 u.2)
    (hkv : k ∈ quotientBlock n v.1 v.2) : False := by
  rcases u with ⟨a,d⟩
  rcases v with ⟨b,e⟩
  obtain ⟨ha,haD,hBa,hd,hdD,hda⟩ := hu
  obtain ⟨hb,hbD,hBb,he,heD,hdb⟩ := hv
  obtain ⟨i,hi,hia,hki,hm⟩ := block_mem_spec (by omega) hda hku
  obtain ⟨j,hj,hjb,hkj,hl⟩ := block_mem_spec (by omega) hdb hkv
  have hs := shadow_index_injective hN haD hbD (by omega) (by omega)
    hdD heD hm hl hi hj hia hjb (hki.symm.trans hkj)
  have hD : D ≤ D*D := by
    have hh := Nat.mul_le_mul_left D (show 1 ≤ D by omega)
    simpa using hh
  have hab := owned_factor_unique hg ha hb (by omega) (by omega)
    hBa hBb hd hda (hs.1.symm ▸ hdb)
  exact hne (by cases hab; cases hs.1; rfl)

theorem pool_nodup {n D : Nat} {B : Nat → Prop} (hg : Greedy n B)
    (hN : D*D<n) (L : List (Nat × Nat)) (hL : L.Nodup)
    (hv : ∀ t ∈ L, ValidFactor n D B t) :
    (shadowPool n L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons t L ih =>
    have hn := List.nodup_cons.mp hL
    unfold shadowPool
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨block_nodup n t.1 t.2,ih hn.2 (fun u hu => hv u (by simp [hu])),?_⟩
    intro x hx y hy heq
    subst y
    obtain ⟨u,hu,hxu⟩ := List.mem_flatMap.mp hy
    exact distinct_blocks_disjoint hg hN (hv t (by simp)) (hv u (by simp [hu]))
      (fun h => hn.1 (h ▸ hu)) hx hxu

theorem pool_mem_nonprime {n D : Nat} {B : Nat → Prop} (hg : Greedy n B)
    (hN : D*D<n) {L : List (Nat × Nat)}
    (hv : ∀ t ∈ L, ValidFactor n D B t)
    {k : Nat} (hk : k ∈ shadowPool n L) :
    D≤k ∧ k<n ∧ ¬ PrimeLike k := by
  obtain ⟨⟨a,d⟩,ht,hmem⟩ := List.mem_flatMap.mp hk
  obtain ⟨ha,haD,hBa,hd,hdD,hda⟩ := hv (a,d) ht
  obtain ⟨j,hj,hja,hkj,hm⟩ := block_mem_spec (by omega) hda hmem
  dsimp at ha haD hBa hd hdD hda hja hkj hm
  have hD : D≤D*D := by
    have hh := Nat.mul_le_mul_left D (show 1≤D by omega)
    simpa using hh
  have hpos := Nat.mul_pos (show 0<d by omega) hj
  have heq : d*k=n-(a-d*j) := by
    rw [hkj,Nat.mul_add]
    omega
  have hkn := Nat.mul_le_mul_right k (show 1≤d by omega)
  rw [Nat.one_mul] at hkn
  exact ⟨quotient_ge_cutoff hN hdD (by omega) heq,by omega,
    prime_free_shadow (k := k) hg hN ha haD hBa hd hdD hda (by omega) (by omega)⟩

/-- Exact packing inequality: the TOTAL predecessor count over any
duplicate-free list of actual owner/factor pairs fits in a list of
nonprime quotient values. No overlapping multiplicity is charged. -/
theorem shadow_count_le {n D : Nat} {B : Nat → Prop} (hg : Greedy n B)
    (hN : D*D<n) (L : List (Nat × Nat)) (hL : L.Nodup)
    (hv : ∀ t ∈ L, ValidFactor n D B t)
    (C : List Nat) (hc : ∀ k, D≤k → k<n → ¬ PrimeLike k → k∈C) :
    (L.map (fun t => (t.1-1)/t.2)).sum ≤ C.length := by
  have hn := pool_nodup hg hN L hL hv
  have hsub : shadowPool n L ⊆ C := by
    intro k hk
    obtain ⟨h1,h2,h3⟩ := pool_mem_nonprime hg hN hv hk
    exact hc k h1 h2 h3
  have hlen := hn.length_le_of_subset hsub
  unfold shadowPool at hlen
  rw [List.length_flatMap] at hlen
  have heq : L.map (fun t => (quotientBlock n t.1 t.2).length) =
      L.map (fun t => (t.1-1)/t.2) := by
    apply List.map_congr_left
    intro t _
    simp [quotientBlock]
  rwa [heq] at hlen

/-- The sufficient rough-cofactor deadline is not a necessary
condition for prompt acquisition: n=68, p=7 at offset 5. -/
theorem prompt_without_rough {B : Nat → Prop} (hg : Greedy 68 B) :
    B 5 ∧ 7 ∣ 68-5 ∧ 68%7=5 ∧ 3 ∣ (68-5)/7 ∧ 3≤5 := by
  have hB : B 5 := (second_window (q := 3) hg (by decide)
    (fun r hr hlt hc => by
      have h : r=2 := by omega
      subst r
      exact (by decide : ¬ Nat.Coprime 2 68) hc)
    (by decide) (by decide) (by decide)).mpr (by decide)
  exact ⟨hB, by decide, by decide, by decide, by decide⟩

#print axioms factor_unreserved
#print axioms earlier_multiple_rejected
#print axioms quotient_witness
#print axioms quotient_not_rough
#print axioms quotient_ge_cutoff
#print axioms prime_free_shadow
#print axioms shadows_ordered
#print axioms first_residue_positive
#print axioms delayed_first_quotient
#print axioms consecutive_shadow
#print axioms prime_quotient_deadline
#print axioms rough_quotient_deadline
#print axioms shadow_index_injective
#print axioms owned_factor_unique
#print axioms block_nodup
#print axioms block_mem_spec
#print axioms distinct_blocks_disjoint
#print axioms pool_nodup
#print axioms pool_mem_nonprime
#print axioms shadow_count_le
#print axioms prompt_without_rough

end Erdos460.QuotientShadow
