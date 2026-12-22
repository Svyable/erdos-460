/- Exact finite trough replay barrier for Erdős 460. -/
import Quotient460

namespace ErdosGen.Depth460

/-- A witness that the rough harmonic prefix exceeds 4/3. Offset one is always rough. -/
def BreakTrough (n H : Nat) : Prop :=
  Rough PrimeNat n 2 ∨
  (Rough PrimeNat n 3 ∧ ∃ a, 4 ≤ a ∧ a ≤ H ∧ Rough PrimeNat n a)

theorem prime_dvd_mul_split {p x y : Nat} (hp : PrimeNat p)
    (h : p ∣ x*y) : p ∣ x ∨ p ∣ y := by
  by_cases hx : p ∣ x
  · exact Or.inl hx
  · right
    have hc : Nat.Coprime p x := by
      rcases hp.2 (Nat.gcd p x) (Nat.gcd_dvd_left p x) with he | he
      · exact he
      · exact False.elim (hx (he ▸ Nat.gcd_dvd_right p x))
    exact hc.dvd_of_dvd_mul_left h

/-- The product of all positive integers ≤H not divisible by p.
Using all integers avoids requiring a decision procedure for PrimeNat. -/
def avoidProduct (p H : Nat) : Nat :=
  ((List.range (H+1)).filter (fun a => decide (¬ p ∣ a))).prod

theorem prime_not_dvd_prod {p : Nat} (hp : PrimeNat p) (l : List Nat)
    (h : ∀ a ∈ l, ¬ p ∣ a) : ¬ p ∣ l.prod := by
  induction l with
  | nil =>
    intro hd
    simp only [List.prod_nil] at hd
    have := Nat.le_of_dvd (by decide : 0 < (1:Nat)) hd
    have := hp.1
    omega
  | cons x xs ih =>
    intro hd
    rw [List.prod_cons] at hd
    rcases prime_dvd_mul_split hp hd with hx|ht
    · exact h x (by simp) hx
    · exact ih (fun a ha => h a (by simp [ha])) ht

theorem avoid_not_dvd {p H : Nat} (hp : PrimeNat p) : ¬ p ∣ avoidProduct p H := by
  apply prime_not_dvd_prod hp
  intro a ha
  exact of_decide_eq_true (List.mem_filter.mp ha).2

theorem avoid_pos {p H : Nat} (hp : PrimeNat p) : 0 < avoidProduct p H := by
  by_cases h : avoidProduct p H = 0
  · exact False.elim (avoid_not_dvd hp (h ▸ Nat.dvd_zero p))
  · omega

theorem avoid_other_prime {p H q : Nat} (hp : PrimeNat p) (hq : PrimeNat q)
    (hne : q ≠ p) (hle : q ≤ H) : q ∣ avoidProduct p H := by
  apply member_dvd_product
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by omega),?_⟩
  apply decide_eq_true_eq.mpr
  intro hd
  rcases hq.2 p hd with he|he
  · have := hp.1
    omega
  · exact hne he.symm

theorem add_center {n K H : Nat} (hn : 2 ≤ n)
    (hc : CenterTwo n H) (hk : ∀ q, PrimeNat q → q≤H → q ∣ K) :
    CenterTwo (n+K) H := by
  intro q hq hle
  rw [show n+K-2=(n-2)+K by omega]
  exact Nat.dvd_add (hc q hq hle) (hk q hq hle)

theorem rough_three_from_center {n H : Nat} (hn : H<n) (hH : 3≤H)
    (hc : CenterTwo n H) : Rough PrimeNat n 3 := by
  intro q hq hle hd
  have h := Nat.dvd_sub (hc q hq (by omega)) hd
  rw [show n-2-(n-3)=1 by omega] at h
  have := Nat.le_of_dvd (by decide : 0 < (1:Nat)) h
  have := hq.1
  omega

/-- If a shift leaves all prime residues except p at center two, the
first legal offset p+2 is rough as soon as the p-residue moves. -/
theorem shifted_rough_p {n H p S : Nat} (hn : H<n) (hp : PrimeNat p)
    (hle : p+2≤H) (hc : CenterTwo n H)
    (hs : ¬ p ∣ S)
    (hother : ∀ q, PrimeNat q → q≤H → q≠p → q∣S) :
    Rough PrimeNat (n+S) (p+2) := by
  intro q hq hqa hd
  by_cases hqp : q=p
  · subst q
    have hbase := Nat.dvd_sub (hc p hp (by omega)) (Nat.dvd_refl p)
    rw [show n-2-p=n-(p+2) by omega] at hbase
    have e : n+S-(p+2)=(n-(p+2))+S := by omega
    rw [e] at hd
    exact hs ((Nat.dvd_add_iff_right hbase).mpr hd)
  · have hbase := Nat.dvd_add (hc q hq (by omega)) (hother q hq (by omega) hqp)
    have hdiff := Nat.dvd_sub hbase hd
    rw [show (n-2)+S-(n+S-(p+2))=p by omega] at hdiff
    rcases hp.2 q hdiff with he|he
    · have := hq.1
      omega
    · exact hqp he

theorem shifted_rough_two {n H S : Nat} (hn : H<n) (hH : 2≤H)
    (hc : CenterTwo n H) (hs : ¬ 2 ∣ S) :
    Rough PrimeNat (n+S) 2 := by
  intro q hq hle hd
  have he : q=2 := by have := hq.1; omega
  subst q
  rw [show n+S-2=(n-2)+S by omega] at hd
  exact hs ((Nat.dvd_add_iff_right (hc 2 prime_two hH)).mpr hd)

theorem shifted_rough_three {n H p S : Nat} (hn : H<n) (hH : 3≤H)
    (hc : CenterTwo n H)
    (hother : ∀ q, PrimeNat q → q≤H → q≠p → q∣S)
    (hp3 : p≤3 → ¬ p∣n+S-3) :
    Rough PrimeNat (n+S) 3 := by
  intro q hq hle hd
  by_cases hqp : q=p
  · subst q
    exact hp3 hle hd
  · have hbase := Nat.dvd_add (hc q hq (by omega)) (hother q hq (by omega) hqp)
    have h := Nat.dvd_sub hbase hd
    rw [show (n-2)+S-(n+S-3)=1 by omega] at h
    have := Nat.le_of_dvd (by decide : 0 < (1:Nat)) h
    have := hq.1
    omega

/-- Dropping a prime from the proposed progression modulus always allows
an arbitrarily late endpoint with a prefix witness above 4/3. -/
theorem missing_prime_breaks_trough {n H D p : Nat} (hn : H<n) (hH : 5≤H)
    (hD : 0<D) (hp : PrimeNat p) (hle : p+2≤H)
    (hc : CenterTwo n H) (hmiss : ¬ p∣D) (N : Nat) :
    ∃ k, N≤n+D*k ∧ BreakTrough (n+D*k) H := by
  let P := avoidProduct p H
  let M := D*P
  have hP : 0<P := avoid_pos hp
  have hM : 0<M := Nat.mul_pos hD hP
  have hMp : ¬ p∣M := by
    intro hd
    rcases prime_dvd_mul_split hp hd with hh|hh
    · exact hmiss hh
    · exact avoid_not_dvd hp hh
  have hother : ∀ q, PrimeNat q → q≤H → q≠p → q∣M := by
    intro q hq hqH hne
    exact Nat.dvd_trans (avoid_other_prime hp hq hne hqH) (Nat.dvd_mul_left P D)
  let t := p*(N+1)
  let A := n+M*t
  have hA : H<A := by unfold A; omega
  have hN : N≤A := by
    have h1 : N+1 ≤ t := by
      have hp1 : 1≤p := by have := hp.1; omega
      simpa [t] using Nat.mul_le_mul_right (N+1) hp1
    have h2 : t ≤ M*t := by simpa using Nat.mul_le_mul_right t (by omega : 1≤M)
    unfold A
    omega
  have hAc : CenterTwo A H := by
    apply add_center (by omega : 2≤n) hc
    intro q hq hqH
    by_cases he : q=p
    · subst q
      unfold t
      rw [← Nat.mul_assoc, Nat.mul_comm M p, Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (hother q hq hqH he) (Nat.dvd_mul_right M t)
  have finish : ∀ l, BreakTrough (A+M*l) H → ∃ k, N≤n+D*k ∧ BreakTrough (n+D*k) H := by
    intro l hl
    have eq : n+D*(P*(t+l))=A+M*l := by
      unfold A M
      simp [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    refine ⟨P*(t+l),?_,?_⟩
    · rw [eq]; omega
    · rw [eq]; exact hl
  by_cases hp2 : p=2
  · subst p
    apply finish 1
    unfold BreakTrough
    simp only [Nat.mul_one]
    exact Or.inl (shifted_rough_two hA (by omega) hAc hMp)
  · have hpgt : 2<p := by have := hp.1; omega
    by_cases hp3 : p=3
    · have h1 : ¬ p∣M*1 := by simpa using hMp
      have h2 : ¬ p∣M*2 := by
        intro hd
        rcases prime_dvd_mul_split hp hd with ha|ha
        · exact hMp ha
        · have := Nat.le_of_dvd (by decide : 0 < (2:Nat)) ha
          omega
      by_cases hb : p∣A+M*1-3
      · apply finish 2
        right
        refine ⟨shifted_rough_three hA (by omega) hAc
          (fun q hq hqH hne => Nat.dvd_trans (hother q hq hqH hne) (Nat.dvd_mul_right M 2)) (fun _ hd => ?_),p+2,by omega,hle,
          shifted_rough_p hA hp hle hAc h2
            (fun q hq hqH hne => Nat.dvd_trans (hother q hq hqH hne) (Nat.dvd_mul_right M 2))⟩
        have hdiff := Nat.dvd_sub hd hb
        rw [show A+M*2-3-(A+M*1-3)=M by omega] at hdiff
        exact hMp hdiff
      · apply finish 1
        right
        exact ⟨shifted_rough_three hA (by omega) hAc
          (fun q hq hqH hne => Nat.dvd_trans (hother q hq hqH hne) (Nat.dvd_mul_right M 1)) (fun _ => hb),
          p+2,by omega,hle,shifted_rough_p hA hp hle hAc h1
            (fun q hq hqH hne => Nat.dvd_trans (hother q hq hqH hne) (Nat.dvd_mul_right M 1))⟩
    · apply finish 1
      simp only [Nat.mul_one]
      right
      exact ⟨shifted_rough_three hA (by omega) hAc hother (by omega),
        p+2,by omega,hle,shifted_rough_p hA hp hle hAc hMp hother⟩

/-- All primes through H-2 suffice: every offset other than 1 or 3
has a visible divisor of its translate. -/
theorem center_short_spectrum {n H a : Nat} (hn : H<n) (hH : 5≤H)
    (ha : 0<a) (haH : a≤H) (hc : CenterTwo n (H-2)) :
    Rough PrimeNat n a ↔ a=1 ∨ a=3 := by
  constructor
  · intro hr
    by_cases h1 : a=1
    · exact Or.inl h1
    by_cases h3 : a=3
    · exact Or.inr h3
    by_cases h2 : a=2
    · subst a
      exact False.elim (hr 2 prime_two (by decide) (hc 2 prime_two (by omega)))
    have hgt : 1<a-2 := by omega
    obtain ⟨p,hp,hd⟩ := exists_prime_dvd hgt
    have hl := Nat.le_of_dvd (by omega : 0<a-2) hd
    have hbase := Nat.dvd_sub (hc p hp (by omega)) hd
    rw [show n-2-(a-2)=n-a by omega] at hbase
    exact False.elim (hr p hp (by omega) hbase)
  · rintro (rfl|rfl)
    · intro p hp hl _
      have := hp.1
      omega
    · exact rough_three_from_center (by omega : H-2<n) (by omega) hc

/-- Exact eventual one-sided replay condition at a center-two trough. -/
theorem trough_modulus_iff {n H D : Nat} (hn : H<n) (hH : 5≤H)
    (hD : 0<D) (hc : CenterTwo n H) :
    (∃ N, ∀ k, N≤n+D*k → ¬ BreakTrough (n+D*k) H) ↔
      (∀ p, PrimeNat p → p≤H-2 → p∣D) := by
  constructor
  · rintro ⟨N,hN⟩ p hp hl
    by_cases hd : p∣D
    · exact hd
    · obtain ⟨k,hk,hbreak⟩ := missing_prime_breaks_trough hn hH hD hp (by omega) hc hd N
      exact False.elim (hN k hk hbreak)
  · intro h
    refine ⟨0,?_⟩
    intro k _ hb
    have hcn : CenterTwo (n+D*k) (H-2) := by
      apply add_center (by omega : 2≤n) (fun q hq hl => hc q hq (by omega))
      intro q hq hl
      exact Nat.dvd_trans (h q hq hl) (Nat.dvd_mul_right D k)
    have hn' : H<n+D*k := by omega
    rcases hb with hb|⟨_,a,ha,haH,hr⟩
    · have he := (center_short_spectrum hn' hH (by decide : 0<2) (by omega) hcn).mp hb
      omega
    · have he := (center_short_spectrum hn' hH (by omega : 0<a) haH hcn).mp hr
      omega

#print axioms missing_prime_breaks_trough
#print axioms center_short_spectrum
#print axioms trough_modulus_iff


/-- Finite primality check equivalent to the existing PrimeNat predicate. -/
def primeB (p : Nat) : Bool :=
  decide (1<p) && (List.range (p+1)).all (fun d => decide (d∣p → d=1 ∨ d=p))

theorem primeB_iff (p : Nat) : primeB p = true ↔ PrimeNat p := by
  unfold primeB PrimeNat
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro d hd
    have hle := Nat.le_of_dvd (by omega : 0<p) hd
    exact h d (by omega) hd
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun d _ hd => h d hd⟩

def primesThrough (H : Nat) : List Nat :=
  (List.range (H+1)).filter primeB

def primorial (H : Nat) : Nat := (primesThrough H).prod

theorem mem_primesThrough (H p : Nat) :
    p ∈ primesThrough H ↔ PrimeNat p ∧ p≤H := by
  simp only [primesThrough,List.mem_filter,List.mem_range,primeB_iff]
  constructor
  · rintro ⟨h1,h2⟩; exact ⟨h2,by omega⟩
  · rintro ⟨h1,h2⟩; exact ⟨by omega,h1⟩

theorem distinct_primes_prod_dvd (l : List Nat) (hnd : l.Nodup)
    (hp : ∀ p∈l, PrimeNat p) (D : Nat) (hd : ∀ p∈l, p∣D) :
    l.prod∣D := by
  induction l generalizing D with
  | nil => simp
  | cons p l ih =>
    have hpp := hp p (by simp)
    obtain ⟨d,hd'⟩ := hd p (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have h : ∀ q ∈ l, q∣d := by
      intro q hq
      have hqp : q≠p := by intro he; subst q; exact hnd'.1 hq
      have hqq := hp q (by simp [hq])
      have hdiv := hd q (by simp [hq])
      rw [hd'] at hdiv
      exact (distinct_prime_coprime hpp hqq hqp).dvd_of_dvd_mul_left hdiv
    obtain ⟨k,hk⟩ := ih hnd'.2 (fun q hq => hp q (by simp [hq])) d h
    refine ⟨k,?_⟩
    rw [List.prod_cons,hd',hk,Nat.mul_assoc]

theorem primorial_div_iff (H D : Nat) :
    primorial H∣D ↔ (∀ p, PrimeNat p → p≤H → p∣D) := by
  constructor
  · intro h p hp hle
    exact Nat.dvd_trans (member_dvd_product _ ((mem_primesThrough H p).mpr ⟨hp,hle⟩)) h
  · intro hd
    apply distinct_primes_prod_dvd
    · exact List.Nodup.sublist List.filter_sublist List.nodup_range
    · intro p hp
      exact ((mem_primesThrough H p).mp hp).1
    · intro p hp
      obtain ⟨hpp,hle⟩ := (mem_primesThrough H p).mp hp
      exact hd p hpp hle

theorem primorial_pos (H : Nat) : 0<primorial H := by
  unfold primorial
  have h : ∀ p∈primesThrough H, 1≤p := by
    intro p hp
    have := ((mem_primesThrough H p).mp hp).1.1
    omega
  have he := depth_budget 1 (primesThrough H) h
  simp at he
  exact he

/-- The exact least eventual one-sided prefix-replay modulus is the
primorial through H-2. No assumption that a progression preserves residues. -/
theorem primorial_replay_iff {n H D : Nat} (hn : H<n) (hH : 5≤H)
    (hD : 0<D) (hc : CenterTwo n H) :
    (∃ N, ∀ k, N≤n+D*k → ¬ BreakTrough (n+D*k) H) ↔ primorial (H-2)∣D :=
  (trough_modulus_iff hn hH hD hc).trans (primorial_div_iff (H-2) D).symm

theorem minimum_replay_modulus {n H : Nat} (hn : H<n) (hH : 5≤H)
    (hc : CenterTwo n H) :
    (∃ N, ∀ k, N≤n+primorial (H-2)*k → ¬ BreakTrough (n+primorial (H-2)*k) H) ∧
    (∀ D, 0<D → (∃ N, ∀ k, N≤n+D*k → ¬ BreakTrough (n+D*k) H) → primorial (H-2)≤D) := by
  refine ⟨(primorial_replay_iff hn hH (primorial_pos _) hc).mpr (Nat.dvd_refl _),?_⟩
  intro D hD h
  exact Nat.le_of_dvd hD ((primorial_replay_iff hn hH hD hc).mp h)

theorem small_modulus_control : primorial (11-2) = 210 := by decide

#print axioms primorial_replay_iff
#print axioms minimum_replay_modulus

/-- Every offset satisfying the rough condition is accepted in either
greedy convention, so the finite rough sum can omit the scan. -/
theorem rough_selected {n a : Nat} (anchor : Bool) (ha : 0<a) (han : a<n)
    (hr : Rough PrimeNat n a) : a∈scan anchor n a := by
  by_cases h1 : a=1
  · subst a
    exact (scan_step anchor n 0).mpr (Or.inl rfl)
  · apply Classical.byContradiction
    intro hn
    obtain ⟨b,hb,_,q,hq,hd,hqd⟩ := rejected_prime_owner (anchor:=anchor) (by omega) han hn
    have hl := Nat.le_of_dvd (by omega : 0<a-b) hqd
    exact hr q hq (by omega) hd

def roughB (n a : Nat) : Bool :=
  (primesThrough a).all (fun q => decide (¬ q∣n-a))

theorem roughB_iff (n a : Nat) : roughB n a = true ↔ Rough PrimeNat n a := by
  simp only [roughB,List.all_eq_true,mem_primesThrough,decide_eq_true_eq,Rough]
  constructor
  · intro h q hp hle
    exact h q ⟨hp,hle⟩
  · intro h q hq
    exact h q hq.1 hq.2

def roughList (n H : Nat) : List Nat :=
  (List.range (H+1)).filter (fun a => decide (0<a) && roughB n a)

theorem mem_roughList (n H a : Nat) :
    a ∈ roughList n H ↔ 0<a ∧ a≤H ∧ Rough PrimeNat n a := by
  simp only [roughList,List.mem_filter,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,roughB_iff]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨h2,by omega,h3⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨by omega,h1,h3⟩

theorem roughList_nodup (n H : Nat) : (roughList n H).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

/-- For any positive integral common denominator W divisible by all
1≤a≤H, scaledMass/W is exactly the finite rough harmonic sum. -/
def scaledMass (n H W : Nat) : Nat :=
  ((roughList n H).map (fun a => W/a)).sum

theorem map_sum_perm {l r : List Nat} (h : l.Perm r) (f : Nat → Nat) :
    (l.map f).sum = (r.map f).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem map_sum_subset {l r : List Nat} (hnd : l.Nodup) (hsub : ∀ a∈l, a∈r)
    (f : Nat → Nat) : (l.map f).sum ≤ (r.map f).sum := by
  induction l generalizing r with
  | nil => simp
  | cons x xs ih =>
    have hx := hsub x (by simp)
    have he := map_sum_perm (List.perm_cons_erase hx) f
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ a∈xs, a∈r.erase x := by
      intro a ha
      have hne : a≠x := by intro he; subst a; exact hnd'.1 ha
      exact (List.mem_erase_of_ne hne).mpr (hsub a (by simp [ha]))
    have h := ih hnd'.2 hsub' 
    simp only [List.map_cons,List.sum_cons] at he ⊢
    omega

theorem break_mass {n H W : Nat} (hH : 5≤H) (hW : 0<W)
    (hdiv : ∀ a, 0<a → a≤H → a∣W) (hb : BreakTrough n H) :
    4*W < 3*scaledMass n H W := by
  have h1 : Rough PrimeNat n 1 := by
    intro q hq hle _
    have := hq.1
    omega
  rcases hb with h2|⟨h3,a,ha,haH,hr⟩
  · have hh : ∀ m∈[1,2], m∈roughList n H := by
      intro m hm
      simp at hm
      rcases hm with rfl|rfl
      · exact (mem_roughList n H 1).mpr ⟨by decide,by omega,h1⟩
      · exact (mem_roughList n H 2).mpr ⟨by decide,by omega,h2⟩
    have hl := map_sum_subset (l:=[1,2]) (r:=roughList n H) (by decide) hh (fun a => W/a)
    have h2w := Nat.mul_div_cancel' (hdiv 2 (by decide) (by omega))
    simp at hl
    change 4*W < 3*((roughList n H).map (fun a => W/a)).sum
    omega
  · have hh : ∀ m∈[1,3,a], m∈roughList n H := by
      intro m hm
      simp at hm
      rcases hm with he|he|he
      · subst m
        exact (mem_roughList n H 1).mpr ⟨by decide,by omega,h1⟩
      · subst m
        exact (mem_roughList n H 3).mpr ⟨by decide,by omega,h3⟩
      · subst m
        exact (mem_roughList n H a).mpr ⟨by omega,haH,hr⟩
    have hnd : ([1,3,a] : List Nat).Nodup := by
      simp [show 1≠a by omega,show 3≠a by omega]
    have hl := map_sum_subset hnd hh (fun a => W/a)
    have h3w := Nat.mul_div_cancel' (hdiv 3 (by decide) (by omega))
    have hpos : 0<W/a := Nat.div_pos (Nat.le_of_dvd hW (hdiv a (by omega) haH)) (by omega)
    simp at hl
    change 4*W < 3*((roughList n H).map (fun a => W/a)).sum
    omega

theorem center_mass {n H W : Nat} (hn : H<n) (hH : 5≤H)
    (hc : CenterTwo n (H-2)) (hdiv : 3∣W) :
    3*scaledMass n H W = 4*W := by
  have hp : (roughList n H).Perm [1,3] := by
    apply (List.perm_ext_iff_of_nodup (roughList_nodup n H) (by decide)).mpr
    intro a
    rw [mem_roughList]
    constructor
    · rintro ⟨ha,haH,hr⟩
      have he := (center_short_spectrum hn hH ha haH hc).mp hr
      simp [he]
    · intro hm
      simp at hm
      rcases hm with rfl|rfl
      · exact ⟨by decide,by omega,(center_short_spectrum hn hH (by decide) (by omega) hc).mpr (Or.inl rfl)⟩
      · exact ⟨by decide,by omega,(center_short_spectrum hn hH (by decide) (by omega) hc).mpr (Or.inr rfl)⟩
  have e := map_sum_perm hp (fun a => W/a)
  simp at e
  unfold scaledMass
  rw [e]
  have h := Nat.mul_div_cancel' hdiv
  omega

/-- Exact minimum progression modulus for eventual preservation of
rough harmonic mass ≤4/3 at the finite center-two prefix. -/
theorem exact_mass_replay {n H D W : Nat} (hn : H<n) (hH : 5≤H)
    (hD : 0<D) (hc : CenterTwo n H) (hW : 0<W)
    (hdiv : ∀ a, 0<a → a≤H → a∣W) :
    (∃ N, ∀ k, N≤n+D*k → 3*scaledMass (n+D*k) H W≤4*W) ↔ primorial (H-2)∣D := by
  constructor
  · rintro ⟨N,hN⟩
    apply (primorial_replay_iff hn hH hD hc).mp
    refine ⟨N,?_⟩
    intro k hk hb
    have hl := break_mass hH hW hdiv hb
    have hh := hN k hk
    omega
  · intro hp
    refine ⟨0,?_⟩
    intro k _
    have h := (primorial_div_iff (H-2) D).mp hp
    have hcn : CenterTwo (n+D*k) (H-2) := by
      apply add_center (by omega : 2≤n) (fun q hq hl => hc q hq (by omega))
      intro q hq hl
      exact Nat.dvd_trans (h q hq hl) (Nat.dvd_mul_right D k)
    have he := center_mass (by omega : H<n+D*k) hH hcn (hdiv 3 (by decide) (by omega))
    omega

#print axioms rough_selected
#print axioms exact_mass_replay

def denominator (H : Nat) : Nat := ((List.range H).map (·+1)).prod

theorem denominator_pos (H : Nat) : 0<denominator H := by
  unfold denominator
  have h := depth_budget 1 ((List.range H).map (·+1)) (by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    omega)
  simp at h
  omega

theorem denominator_dvd {H a : Nat} (ha : 0<a) (hle : a≤H) : a∣denominator H := by
  apply member_dvd_product
  exact List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩

theorem harmonic_prefix_replay {n H D : Nat} (hn : H<n) (hH : 5≤H)
    (hD : 0<D) (hc : CenterTwo n H) :
    (∃ N, ∀ k, N≤n+D*k →
      3*scaledMass (n+D*k) H (denominator H)≤4*denominator H) ↔ primorial (H-2)∣D :=
  exact_mass_replay hn hH hD hc (denominator_pos H) (fun _a ha hle => denominator_dvd ha hle)

def canonicalCenter (H : Nat) : Nat := primorial H*(H+1)+2

theorem canonical_center_profile (H : Nat) : CenterTwo (canonicalCenter H) H := by
  intro q hq hle
  unfold canonicalCenter
  rw [Nat.add_sub_cancel]
  exact Nat.dvd_trans ((primorial_div_iff H (primorial H)).mp (Nat.dvd_refl _) q hq hle)
    (Nat.dvd_mul_right _ _)

theorem canonical_center_lt (H : Nat) : H<canonicalCenter H := by
  have h : 1≤primorial H := primorial_pos H
  have hh := Nat.mul_le_mul_right (H+1) h
  unfold canonicalCenter
  simp at hh
  omega

theorem canonical_replay_iff (H D : Nat) (hH : 5≤H) (hD : 0<D) :
    (∃ N, ∀ k, N≤canonicalCenter H+D*k →
      3*scaledMass (canonicalCenter H+D*k) H (denominator H)≤4*denominator H) ↔
    primorial (H-2)∣D :=
  harmonic_prefix_replay (canonical_center_lt H) hH hD (canonical_center_profile H)

theorem concrete_control :
    roughList 2312 11 = [1,3] ∧ roughList 2342 11 = [1,3,9] ∧
      primorial 9 = 210 := by decide

#print axioms harmonic_prefix_replay
#print axioms canonical_replay_iff
#print axioms concrete_control
end ErdosGen.Depth460

