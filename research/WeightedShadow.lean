import QuotientShadow

namespace Erdos460.WeightedShadow
open Erdos460.OwnerWall Erdos460.QuotientShadow

def total (w : Nat → Nat) (xs : List Nat) : Nat := (xs.map w).sum

theorem total_cons (w : Nat → Nat) (x : Nat) (xs : List Nat) :
    total w (x::xs) = w x + total w xs := rfl

theorem total_append (w : Nat → Nat) (xs ys : List Nat) :
    total w (xs++ys) = total w xs + total w ys := by
  simp [total, List.sum_append]

theorem total_erase (w : Nat → Nat) (xs : List Nat) (x : Nat)
    (hx : x ∈ xs) : total w xs = w x + total w (xs.erase x) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      rw [List.erase_cons_head, total_cons]
    · have hxy : x ∈ ys := by simpa [h, Ne.symm h] using hx
      have he : (y::ys).erase x = y::ys.erase x := by
        simp [h]
      rw [he, total_cons, total_cons, ih hxy]
      omega

/-- Weighted finite packing, with no duplicate counting in the source. -/
theorem total_le_of_subset (w : Nat → Nat) (xs ys : List Nat)
    (hn : xs.Nodup) (hs : xs ⊆ ys) : total w xs ≤ total w ys := by
  induction xs generalizing ys with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    have hx := hs (by simp : x ∈ x::xs)
    have hsub : xs ⊆ ys.erase x := by
      intro y hy
      have hne : y ≠ x := by
        intro h
        exact hnot (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hs (by simp [hy]))
    rw [total_cons, total_erase w ys x hx]
    exact Nat.add_le_add_left (ih _ hnd hsub) _

theorem total_const_lower (w : Nat → Nat) (xs : List Nat) (v : Nat)
    (h : ∀ x ∈ xs, v ≤ w x) : xs.length*v ≤ total w xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, total_cons]
    omega

/-- The K chronologically FIRST hits, independent of the eventual owner. -/
def firstQuotients (n d K : Nat) : List Nat :=
  (List.range K).map (fun i => n/d-i)

def firstPool (n K : Nat) (L : List (Nat × Nat)) : List Nat :=
  L.flatMap (fun t => firstQuotients n t.2 K)

theorem first_hit_arithmetic {n D a d K i : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (hN : D*D<n) (hv : ValidFactor n D B (a,d))
    (hdelay : K*d<a) (hi : i<K) :
    0<n%d+d*i ∧ n%d+d*i<a ∧
    d*(n/d-i)=n-(n%d+d*i) ∧ i≤n/d := by
  obtain ⟨ha,haD,hBa,hd,hdD,hda⟩ := hv
  dsimp at ha haD hBa hd hdD hda
  have hD : D≤D*D := by
    have hh := Nat.mul_le_mul_left D (show 1≤D by omega)
    simpa using hh
  have han : a<n := by omega
  have hr := first_residue_positive hg ha han hBa hd hda
  have hlt := Nat.mod_lt n (show 0<d by omega)
  have hmul := Nat.mul_le_mul_left d (show i+1≤K by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d K] at hmul
  have hs : n%d+d*i<a := by omega
  have hdiv := Nat.mod_add_div n d
  have hle : i≤n/d := by
    by_cases h : i≤n/d
    · exact h
    have hh := Nat.mul_le_mul_left d (show n/d≤i by omega)
    omega
  refine ⟨by omega,hs,?_,hle⟩
  rw [Nat.mul_sub_left_distrib]
  omega

theorem first_member {n D a d K k : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (hN : D*D<n) (hv : ValidFactor n D B (a,d))
    (hdelay : K*d<a) (hk : k∈firstQuotients n d K) :
    n-D<d*k ∧ d*k<n ∧ ¬PrimeLike k ∧
    ∃ r b q, 0<r ∧ r<a ∧ d*k=n-r ∧ b<r ∧
      (b=0 ∨ B b) ∧ 1<q ∧ q≤r-b ∧ q∣k ∧ q∣n-b ∧ Nat.Coprime q d := by
  obtain ⟨i,hi,hie⟩ := List.mem_map.mp hk
  have hlt := List.mem_range.mp hi
  obtain ⟨hr,hra,hk',_⟩ := first_hit_arithmetic hg hN hv hdelay hlt
  obtain ⟨ha,haD,hBa,hd,hdD,hda⟩ := hv
  dsimp at ha haD hBa hd hdD hda
  change n/d-i=k at hie
  rw [hie] at hk'
  have hD : D≤D*D := by
    have hh := Nat.mul_le_mul_left D (show 1≤D by omega)
    simpa using hh
  have han : a<n := by omega
  have h1 : n-D<d*k := by omega
  have h2 : d*k<n := by omega
  refine ⟨h1,h2,prime_free_shadow (k:=k) hg hN ha haD hBa hd hdD hda
    (by omega) h2,?_⟩
  obtain ⟨b,q,hb,hbo,hq,hqr,hqk,hqb,hcop⟩ :=
    quotient_witness hg ha han hBa hd hda hr hra hk'
  exact ⟨n%d+d*i,b,q,hr,hra,hk',hb,hbo,hq,hqr,hqk,hqb,hcop⟩

theorem first_block_nodup {n D a d K : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (hN : D*D<n) (hv : ValidFactor n D B (a,d))
    (hdelay : K*d<a) : (firstQuotients n d K).Nodup := by
  have hle : ∀ i∈List.range K, i≤n/d := by
    intro i hi
    exact (first_hit_arithmetic hg hN hv hdelay (List.mem_range.mp hi)).2.2.2
  unfold firstQuotients List.Nodup
  rw [List.pairwise_map]
  -- A direct induction on the range provides pairwise distinctness.
  have hmap : ∀ (l : List Nat), l.Nodup → (∀ i∈l, i≤n/d) →
      (l.map (fun i => n/d-i)).Nodup := by
    intro l hn hb
    induction l with
    | nil => exact List.nodup_nil
    | cons i l ih =>
      obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
      rw [List.map_cons,List.nodup_cons]
      constructor
      · intro h
        obtain ⟨j,hj,he⟩ := List.mem_map.mp h
        have h1 := hb i (by simp)
        have h2 := hb j (by simp [hj])
        have : i=j := by omega
        exact hnot (this ▸ hj)
      · exact ih hnd (fun j hj => hb j (by simp [hj]))
  exact List.pairwise_map.mp (hmap _ List.nodup_range hle)

theorem first_distinct {n D K : Nat} {B : Nat → Prop} {u v : Nat × Nat}
    (hg : Greedy n B) (hN : D*D<n) (hu : ValidFactor n D B u)
    (hv : ValidFactor n D B v) (hdu : K*u.2<u.1) (hdv : K*v.2<v.1)
    (hne : u≠v) {k : Nat} (hku : k∈firstQuotients n u.2 K)
    (hkv : k∈firstQuotients n v.2 K) : False := by
  rcases u with ⟨a,d⟩
  rcases v with ⟨b,e⟩
  obtain ⟨h1,h2,_,_⟩ := first_member hg hN hu hdu hku
  obtain ⟨h3,h4,_,_⟩ := first_member hg hN hv hdv hkv
  obtain ⟨ha,haD,hBa,hd,hdD,hda⟩ := hu
  obtain ⟨hb,hbD,hBb,he,heD,hdb⟩ := hv
  dsimp at ha haD hBa hd hdD hda hb hbD hBb he heD hdb
  have hde : d=e := by
    by_cases h : d<e
    · have hlt := shadows_ordered hN h heD h1 h2 h3 h4
      omega
    by_cases h : e<d
    · have hlt := shadows_ordered hN h hdD h3 h4 h1 h2
      omega
    omega
  have hD : D≤D*D := by
    have hh := Nat.mul_le_mul_left D (show 1≤D by omega)
    simpa using hh
  have hab := owned_factor_unique hg ha hb (by omega) (by omega)
    hBa hBb hd hda (hde.symm ▸ hdb)
  exact hne (by cases hab; cases hde; rfl)

theorem first_pool_nodup {n D K : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (hN : D*D<n) (L : List (Nat × Nat)) (hL : L.Nodup)
    (hv : ∀ t∈L, ValidFactor n D B t ∧ K*t.2<t.1) :
    (firstPool n K L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons t L ih =>
    have hn := List.nodup_cons.mp hL
    have ht := hv t (by simp)
    unfold firstPool
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨first_block_nodup hg hN ht.1 ht.2,
      ih hn.2 (fun u hu => hv u (by simp [hu])),?_⟩
    intro x hx y hy heq
    subst y
    obtain ⟨u,hu,hxu⟩ := List.mem_flatMap.mp hy
    have hU := hv u (by simp [hu])
    exact first_distinct hg hN ht.1 hU.1 ht.2 hU.2
      (fun h => hn.1 (h ▸ hu)) hx hxu

/-- General weighted first-hit packing. The weight may be supported on
    a localized quotient interval; every charged point is an actual
    distinct composite with a chronological rejection certificate. -/
theorem weighted_first_pool {n D K : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (hN : D*D<n) (L : List (Nat × Nat)) (hL : L.Nodup)
    (hv : ∀ t∈L, ValidFactor n D B t ∧ K*t.2<t.1)
    (v : Nat × Nat → Nat) (w : Nat → Nat) (C : List Nat)
    (hweight : ∀ t∈L, ∀ k∈firstQuotients n t.2 K, v t≤w k)
    (hcover : ∀ t∈L, ∀ k∈firstQuotients n t.2 K, k∈C) :
    K*(L.map v).sum ≤ total w C := by
  have hn := first_pool_nodup hg hN L hL hv
  have hsub : firstPool n K L ⊆ C := by
    intro k hk
    obtain ⟨t,ht,hkt⟩ := List.mem_flatMap.mp hk
    exact hcover t ht k hkt
  apply Nat.le_trans _ (total_le_of_subset w _ _ hn hsub)
  clear hn hsub hcover C
  induction L with
  | nil => simp [firstPool,total]
  | cons t L ih =>
    have hn := List.nodup_cons.mp hL
    have hlow := total_const_lower w (firstQuotients n t.2 K) (v t)
      (hweight t (by simp))
    have hlen : (firstQuotients n t.2 K).length=K := by simp [firstQuotients]
    rw [hlen] at hlow
    have hrest := ih hn.2 (fun u hu => hv u (by simp [hu]))
      (fun u hu k hk => hweight u (by simp [hu]) k hk)
    change K*(v t+(L.map v).sum)≤total w (firstQuotients n t.2 K ++ firstPool n K L)
    rw [Nat.mul_add,total_append]
    omega

/-- A factor-independent reciprocal tariff on the quotient coordinate.
    Rounding is DOWN on the prime side. No common denominator needed. -/
theorem reciprocal_tariff {n D d k S : Nat}
    (hN : D*D<n) (hd : 0<d) (hdD : d≤D)
    (hk : n-D<d*k) : S/d ≤ (S*k)/(n-D) := by
  have hD : D≤D*D := by
    have hh := Nat.mul_le_mul_left D (show 1≤D by omega)
    simpa using hh
  have hnD : 0<n-D := by omega
  have hs := Nat.mul_div_le S d
  apply (Nat.le_div_iff_mul_le hnD).mpr
  have h1 := Nat.mul_le_mul_left (S/d) (show n-D≤d*k by omega)
  have h2 := Nat.mul_le_mul_right k hs
  rw [← Nat.mul_assoc,Nat.mul_comm (S/d) d] at h1
  omega

/-- Main weighted bridge: a K-delayed factor consumes K disjoint first-hit
    quotient credits. The RHS is an explicitly localizable composite pool.
    This is a necessary finite inequality, not a uniform analytic bound. -/
theorem delayed_reciprocal_budget {n D K S : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (hN : D*D<n) (L : List (Nat × Nat)) (hL : L.Nodup)
    (hv : ∀ t∈L, ValidFactor n D B t ∧ K*t.2<t.1)
    (C : List Nat)
    (hcover : ∀ t∈L, ∀ k∈firstQuotients n t.2 K, n-D<t.2*k → t.2*k<n →
       ¬PrimeLike k → k∈C) :
    K*(L.map (fun t => S/t.2)).sum ≤ total (fun k => (S*k)/(n-D)) C := by
  apply weighted_first_pool hg hN L hL hv (fun t => S/t.2)
    (fun k => (S*k)/(n-D)) C
  · intro t ht k hk
    have h := hv t ht
    have hmem := first_member hg hN h.1 h.2 hk
    exact reciprocal_tariff hN (by have := h.1.2.2.2.1; omega) h.1.2.2.2.2.1 hmem.1
  · intro t ht k hk
    have h := hv t ht
    have hmem := first_member hg hN h.1 h.2 hk
    exact hcover t ht k hk hmem.1 hmem.2.1 hmem.2.2.1

/-- An anchor-coprime first quotient forces a strictly positive
    chronological blocker, rather than a mere anchor collision. -/
theorem positive_first_witness {n D a d K k : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (hN : D*D<n) (hv : ValidFactor n D B (a,d))
    (hdelay : K*d<a) (hk : k∈firstQuotients n d K)
    (hcop : Nat.Coprime k n) :
    ∃ r b q, 0<b ∧ b<r ∧ r<a ∧ B b ∧ d*k=n-r ∧
      1<q ∧ q≤r-b ∧ q∣k ∧ q∣n-b ∧ Nat.Coprime q d := by
  obtain ⟨_,_,_,r,b,q,_,hra,he,hbr,hbo,hq,hqr,hqk,hqb,hqd⟩ :=
    first_member hg hN hv hdelay hk
  have hb0 : b≠0 := by
    intro h
    have hqn : q∣n := by simpa [h] using hqb
    have := common_one hcop hqk hqn
    omega
  have hbb : B b := by
    rcases hbo with h | h
    · exact False.elim (hb0 h)
    · exact h
  exact ⟨r,b,q,by omega,hbr,hra,hbb,he,hq,hqr,hqk,hqb,hqd⟩

/-- Retain only first hits passing the anchor, but preserve quotient
    injectivity across ALL owners/factors. This is an exact localized
    alternative to pretending every prior hit has a positive owner. -/
def positiveFirst (n d K : Nat) : List Nat :=
  (firstQuotients n d K).filter (fun k => decide (Nat.Coprime k n))

def positivePool (n K : Nat) (L : List (Nat × Nat)) : List Nat :=
  L.flatMap (fun t => positiveFirst n t.2 K)

theorem positive_subset {n d K k : Nat} (hk : k∈positiveFirst n d K) :
    k∈firstQuotients n d K ∧ Nat.Coprime k n := by
  have h := List.mem_filter.mp hk
  exact ⟨h.1,of_decide_eq_true h.2⟩

theorem nodup_filter_nat (f : Nat → Bool) (l : List Nat) (h : l.Nodup) :
    (l.filter f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    by_cases hf : f x = true
    · rw [List.filter_cons_of_pos hf,List.nodup_cons]
      exact ⟨fun hmem => hn (List.mem_filter.mp hmem).1,ih ht⟩
    · rw [List.filter_cons_of_neg hf]
      exact ih ht

theorem positive_pool_nodup {n D K : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (hN : D*D<n) (L : List (Nat × Nat)) (hL : L.Nodup)
    (hv : ∀ t∈L, ValidFactor n D B t ∧ K*t.2<t.1) :
    (positivePool n K L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons t L ih =>
    have hn := List.nodup_cons.mp hL
    have ht := hv t (by simp)
    unfold positivePool
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨nodup_filter_nat _ _ (first_block_nodup hg hN ht.1 ht.2),
      ih hn.2 (fun u hu => hv u (by simp [hu])),?_⟩
    intro x hx y hy heq
    subst y
    obtain ⟨u,hu,hxu⟩ := List.mem_flatMap.mp hy
    have hU := hv u (by simp [hu])
    exact first_distinct hg hN ht.1 hU.1 ht.2 hU.2
      (fun h => hn.1 (h ▸ hu)) (positive_subset hx).1 (positive_subset hxu).1

/-- The correct positive-owner currency is the number of ANCHOR-ELIGIBLE
    first hits for each factor, not the length K of the raw shadow.
    Every credit on the RHS can be certified by an actual positive owner. -/
theorem weighted_positive_pool {n D K : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (hN : D*D<n) (L : List (Nat × Nat)) (hL : L.Nodup)
    (hv : ∀ t∈L, ValidFactor n D B t ∧ K*t.2<t.1)
    (v : Nat × Nat → Nat) (w : Nat → Nat) (C : List Nat)
    (hweight : ∀ t∈L, ∀ k∈positiveFirst n t.2 K, v t≤w k)
    (hcover : ∀ t∈L, ∀ k∈positiveFirst n t.2 K, k∈C) :
    (L.map (fun t => (positiveFirst n t.2 K).length*v t)).sum ≤ total w C := by
  have hn := positive_pool_nodup hg hN L hL hv
  have hsub : positivePool n K L ⊆ C := by
    intro k hk
    obtain ⟨t,ht,hkt⟩ := List.mem_flatMap.mp hk
    exact hcover t ht k hkt
  apply Nat.le_trans _ (total_le_of_subset w _ _ hn hsub)
  clear hn hsub hcover C
  induction L with
  | nil => simp [positivePool,total]
  | cons t L ih =>
    have hn := List.nodup_cons.mp hL
    have hlow := total_const_lower w (positiveFirst n t.2 K) (v t)
      (hweight t (by simp))
    have hrest := ih hn.2 (fun u hu => hv u (by simp [hu]))
      (fun u hu k hk => hweight u (by simp [hu]) k hk)
    change (positiveFirst n t.2 K).length*v t+
      (L.map (fun u => (positiveFirst n u.2 K).length*v u)).sum ≤
      total w (positiveFirst n t.2 K ++ positivePool n K L)
    rw [total_append]
    omega

/-- Actual positive-owner budget in reciprocal units. Every C-member
    required by the hypothesis has a witnessed positive chronological
    blocker, not just compositeness. -/
theorem positive_reciprocal_budget {n D K S : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (hN : D*D<n) (L : List (Nat × Nat)) (hL : L.Nodup)
    (hv : ∀ t∈L, ValidFactor n D B t ∧ K*t.2<t.1)
    (C : List Nat)
    (hcover : ∀ t∈L, ∀ k∈positiveFirst n t.2 K, ∀ r b q,
      0<b → b<r → r<t.1 → B b → t.2*k=n-r →
      1<q → q≤r-b → q∣k → q∣n-b → Nat.Coprime q t.2 → k∈C) :
    (L.map (fun t => (positiveFirst n t.2 K).length*(S/t.2))).sum ≤
      total (fun k => (S*k)/(n-D)) C := by
  apply weighted_positive_pool hg hN L hL hv (fun t => S/t.2)
    (fun k => (S*k)/(n-D)) C
  · intro t ht k hk
    have h := hv t ht
    have hmem := first_member hg hN h.1 h.2 (positive_subset hk).1
    exact reciprocal_tariff hN (by have := h.1.2.2.2.1; omega)
      h.1.2.2.2.2.1 hmem.1
  · intro t ht k hk
    have h := hv t ht
    obtain ⟨r,b,q,hb,hbr,hra,hbb,he,hq,hqr,hqk,hqb,hqd⟩ :=
      positive_first_witness hg hN h.1 h.2 (positive_subset hk).1 (positive_subset hk).2
    exact hcover t ht k hk r b q hb hbr hra hbb he hq hqr hqk hqb hqd

/-- The reverse tariff inequality prevents claiming an asymptotic
    gain from reweighting the same incidence pool. With an exact scale
    S, the multiplicative distortion is at most n/(n-D). -/
theorem reciprocal_tariff_reverse {n D d k S : Nat}
    (hdiv : d∣S) (hk : d*k≤n) :
    (n-D)*((S*k)/(n-D)) ≤ n*(S/d) := by
  have h1 := Nat.mul_div_le (S*k) (n-D)
  have h2 := Nat.mul_le_mul_left (S/d) hk
  have heq : (S/d)*d=S := Nat.div_mul_cancel hdiv
  rw [← Nat.mul_assoc,heq,Nat.mul_comm (S/d) n] at h2
  exact Nat.le_trans h1 h2

/-- The first-hit weighted budget on the exact incidence pool is
    essentially equality; a smaller external capacity bound is needed. -/
theorem first_pool_reverse {n D K S : Nat} {B : Nat → Prop}
    (hg : Greedy n B) (hN : D*D<n) (L : List (Nat × Nat))
    (hv : ∀ t∈L, ValidFactor n D B t ∧ K*t.2<t.1)
    (hdiv : ∀ t∈L, t.2∣S) :
    (n-D)*total (fun k => (S*k)/(n-D)) (firstPool n K L)
      ≤ n*(K*(L.map (fun t => S/t.2)).sum) := by
  have row : ∀ (t : Nat × Nat), ValidFactor n D B t → K*t.2<t.1 → t.2∣S →
      (n-D)*total (fun k => (S*k)/(n-D)) (firstQuotients n t.2 K)
        ≤ n*(K*(S/t.2)) := by
    intro t ht hdelay hs
    let w := fun k => (S*k)/(n-D)
    let xs := firstQuotients n t.2 K
    have hx : ∀ k∈xs, (n-D)*w k ≤ n*(S/t.2) := by
      intro k hk
      exact reciprocal_tariff_reverse hs
        (by have := (first_member hg hN ht hdelay hk).2.1; omega)
    have hall : ∀ l : List Nat,
        (∀ k∈l, (n-D)*w k≤n*(S/t.2)) →
        (n-D)*total w l≤l.length*(n*(S/t.2)) := by
      intro l hl
      induction l with
      | nil => simp [total]
      | cons k l ih =>
        have h := hl k (by simp)
        have hrest := ih (fun j hj => hl j (by simp [hj]))
        rw [total_cons,Nat.mul_add,List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
    have hr := hall xs hx
    have hlen : xs.length=K := by simp [xs,firstQuotients]
    rw [hlen,← Nat.mul_assoc,Nat.mul_comm K n,Nat.mul_assoc] at hr
    exact hr
  induction L with
  | nil => simp [firstPool,total]
  | cons t L ih =>
    have ht := hv t (by simp)
    have hrow := row t ht.1 ht.2 (hdiv t (by simp))
    have hrest := ih (fun u hu => hv u (by simp [hu]))
      (fun u hu => hdiv u (by simp [hu]))
    change (n-D)*total (fun k => (S*k)/(n-D))
      (firstQuotients n t.2 K ++ firstPool n K L) ≤
      n*(K*(S/t.2+(L.map (fun u => S/u.2)).sum))
    rw [total_append,Nat.mul_add,Nat.mul_add K,Nat.mul_add n]
    omega

#print axioms total_le_of_subset
#print axioms total_const_lower
#print axioms first_hit_arithmetic
#print axioms first_member
#print axioms first_block_nodup
#print axioms first_distinct
#print axioms first_pool_nodup
#print axioms weighted_first_pool
#print axioms reciprocal_tariff
#print axioms delayed_reciprocal_budget
#print axioms positive_first_witness
#print axioms positive_subset
#print axioms nodup_filter_nat
#print axioms positive_pool_nodup
#print axioms weighted_positive_pool
#print axioms positive_reciprocal_budget
#print axioms reciprocal_tariff_reverse
#print axioms first_pool_reverse

end Erdos460.WeightedShadow
