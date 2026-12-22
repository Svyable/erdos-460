import Depth460

namespace ErdosGen.Depth460

theorem scan_step (anchor : Bool) (n t : Nat) :
    t+1 ∈ scan anchor n (t+1) ↔
      t+1 = 1 ∨ (scan anchor n t).all
        (fun b => decide (Nat.Coprime (n-(t+1)) (n-b))) = true := by
  simp only [scan]
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => by simp⟩
  · rename_i h
    simp only [h, iff_false]
    intro hm
    have := scan_mem_le anchor n t (t+1) hm
    omega

theorem scan_at_deadline (anchor : Bool) (n t a : Nat) (ha : a ≤ t) :
    a ∈ scan anchor n t ↔ a ∈ scan anchor n a := by
  induction t with
  | zero =>
    have : a = 0 := by omega
    subst a
    rfl
  | succ t ih =>
    by_cases he : a = t+1
    · subst a
      rfl
    · have hal : a ≤ t := by omega
      simp only [scan]
      split
      · simp [he, ih hal]
      · exact ih hal

theorem rejected_prime_owner {anchor : Bool} {n a : Nat}
    (ha : 1 < a) (han : a < n) (h : a ∉ scan anchor n a) :
    ∃ b < a, b ∈ scan anchor n (a-1) ∧
      ∃ q, PrimeNat q ∧ q ∣ n-a ∧ q ∣ a-b := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (n:=a) (by omega)
  subst a
  have hno := fun hyes => h ((scan_step anchor n t).mpr (Or.inr hyes))
  have hfalse := Bool.eq_false_iff.mpr hno
  obtain ⟨b,hb,hbad⟩ := List.all_eq_false.mp hfalse
  have hbl := scan_mem_le anchor n t b hb
  let g := Nat.gcd (n-(t+1)) (n-b)
  have hg0 : 0 < g := by
    by_cases hz : g = 0
    · have hd : g ∣ n-(t+1) := Nat.gcd_dvd_left _ _
      rw [hz] at hd
      simp at hd
      omega
    · omega
  have hg1 : g ≠ 1 := by
    intro e
    have hc : Nat.Coprime (n-(t+1)) (n-b) := e
    exact hbad (decide_eq_true_eq.mpr hc)
  obtain ⟨q,hq,hqd⟩ := exists_prime_dvd (a:=g) (by omega)
  have hd1 := Nat.dvd_trans hqd (Nat.gcd_dvd_left (n-(t+1)) (n-b))
  have hd2 := Nat.dvd_trans hqd (Nat.gcd_dvd_right (n-(t+1)) (n-b))
  have hd := Nat.dvd_sub hd2 hd1
  rw [show n-b-(n-(t+1)) = t+1-b by omega] at hd
  exact ⟨b,by omega,by simpa using hb,q,hq,hd1,hd⟩

/-- If a rejected first visit r is smaller than prime p, a failed retry
at r+p requires a genuinely missing prime of n-r. -/
theorem second_visit_defect {anchor : Bool} {n r p : Nat}
    (hp : PrimeNat p) (hrp : r < p) (han : r+p < n)
    (hr : r ∉ scan anchor n r)
    (hfail : r+p ∉ scan anchor n (r+p)) :
    ∃ q, PrimeNat q ∧ q ≤ r+p ∧ ¬ q ∣ n-r ∧ p%q = (n-r)%q := by
  obtain ⟨b,hb,hbm,q,hq,hqa,hqb⟩ :=
    rejected_prime_owner (anchor:=anchor) (n:=n) (a:=r+p) (by have := hp.1; omega) han hfail
  have hqle := Nat.le_of_dvd (by omega : 0 < r+p-b) hqb
  have hmissing : ¬ q ∣ n-r := by
    intro hqn
    have hd := Nat.dvd_sub hqn hqa
    rw [show n-r-(n-(r+p)) = p by omega] at hd
    rcases hp.2 q hd with h1 | he
    · have := hq.1
      omega
    · subst q
      obtain ⟨k,hk⟩ := hqb
      have hkl : 0 < k := by
        by_cases hz : k = 0
        · simp [hz] at hk
          omega
        · omega
      have hke : k = 1 := by
        by_cases hk1 : k = 1
        · exact hk1
        · have hm : p*2 ≤ p*k := Nat.mul_le_mul_left p (by omega)
          omega
      simp [hke] at hk
      have he : b = r := by omega
      subst b
      exact hr ((scan_at_deadline anchor n (r+p-1) r (by have := hp.1; omega)).mp hbm)
  have he : n-r = n-(r+p)+p := by omega
  have hmod : (n-r)%q = p%q := by
    rw [he,Nat.add_mod,Nat.mod_eq_zero_of_dvd hqa]
    simp
  exact ⟨q,hq,by omega,hmissing,hmod.symm⟩

theorem retry_of_no_defects {anchor : Bool} {n r p : Nat}
    (hp : PrimeNat p) (hrp : r < p) (han : r+p < n)
    (hr : r ∉ scan anchor n r)
    (hclean : ∀ q, PrimeNat q → q ≤ r+p → p%q = (n-r)%q → q ∣ n-r) :
    r+p ∈ scan anchor n (r+p) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨q,hq,hle,hn,hmod⟩ := second_visit_defect hp hrp han hr h
  exact hn (hclean q hq hle hmod)

#print axioms scan_step
#print axioms scan_at_deadline
#print axioms rejected_prime_owner
#print axioms second_visit_defect
#print axioms retry_of_no_defects

end ErdosGen.Depth460

namespace ErdosGen.Depth460

def CenterTwo (n B : Nat) : Prop :=
  ∀ q, PrimeNat q → q ≤ B → q ∣ n-2

theorem prime_two : PrimeNat 2 := by
  constructor
  · decide
  · intro d hd
    have hl := Nat.le_of_dvd (by decide : 0 < (2:Nat)) hd
    have hz : d ≠ 0 := by
      intro h
      subst d
      simp at hd
    omega

/-- The zero anchor itself rejects a candidate sharing any prime of n. -/
theorem anchored_prime_reject {n a q : Nat}
    (ha : 0 < a) (han : a < n) (hq : PrimeNat q)
    (hqn : q ∣ n) (hqa : q ∣ a) : a ∉ scan true n a := by
  intro h
  have hc := anchored_scan_coprime n a a ha han h
  have hd := Nat.dvd_gcd hqn hqa
  rw [show Nat.gcd n a = 1 from hc] at hd
  have hl := Nat.le_of_dvd (by decide : 0 < (1:Nat)) hd
  have := hq.1
  omega

theorem centered_two_dvd_n {n B : Nat} (hn : 2 ≤ n) (hB : 2 ≤ B)
    (hc : CenterTwo n B) : 2 ∣ n := by
  have hd := Nat.dvd_add (hc 2 prime_two hB) (Nat.dvd_refl 2)
  rw [show n-2+2 = n by omega] at hd
  exact hd

theorem centered_two_rejected {n B : Nat} (hn : B < n) (hB : 2 ≤ B)
    (hc : CenterTwo n B) : 2 ∉ scan true n 2 :=
  anchored_prime_reject (by decide) (by omega) prime_two
    (centered_two_dvd_n (by omega) hB hc) (Nat.dvd_refl 2)

theorem centered_three_selected {n B : Nat} (hn : B < n) (hB : 3 ≤ B)
    (hc : CenterTwo n B) : 3 ∈ scan true n 3 := by
  apply Classical.byContradiction
  intro hf
  obtain ⟨b,hb,_,q,hq,hqd,hqb⟩ :=
    rejected_prime_owner (anchor:=true) (n:=n) (a:=3) (by decide) (by omega) hf
  have hqle := Nat.le_of_dvd (by omega : 0 < 3-b) hqb
  have hd := Nat.dvd_sub (hc q hq (by omega)) hqd
  rw [show n-2-(n-3)=1 by omega] at hd
  have hl := Nat.le_of_dvd (by decide : 0 < (1:Nat)) hd
  have := hq.1
  omega

theorem centered_shift_prime_selected {n B p : Nat} (hp : PrimeNat p)
    (hp2 : 2 < p) (hle : p+2 ≤ B) (hn : B < n) (hc : CenterTwo n B) :
    p+2 ∈ scan true n (p+2) := by
  rw [Nat.add_comm p 2]
  exact retry_of_no_defects hp hp2 (by omega)
    (centered_two_rejected hn (by omega) hc)
    (fun q hq hl _ => hc q hq (by omega))

theorem reject_from_owner {n a b q : Nat} (ha : 1 < a) (hb : b < a)
    (hown : b ∈ scan true n b) (hq : PrimeNat q)
    (hd1 : q ∣ n-a) (hd2 : q ∣ n-b) : a ∉ scan true n a := by
  intro h
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (n:=a) (by omega)
  subst a
  rcases (scan_step true n t).mp h with h1 | hall
  · omega
  have hm := (scan_at_deadline true n t b (by omega)).mpr hown
  have hc := decide_eq_true_eq.mp (List.all_eq_true.mp hall b hm)
  have hd := Nat.dvd_gcd hd1 hd2
  rw [show Nat.gcd (n-(t+1)) (n-b) = 1 from hc] at hd
  have hl := Nat.le_of_dvd (by decide : 0 < (1:Nat)) hd
  have := hq.1
  omega

/-- Exact anchored spectrum up to B in the center-two CRT shadow.
Only the positive offsets are described. -/
theorem centered_two_spectrum {n B a : Nat} (hn : B < n)
    (hB : 4 ≤ B) (ha : 0 < a) (hab : a ≤ B) (hc : CenterTwo n B) :
    a ∈ scan true n a ↔ a = 1 ∨ a = 3 ∨
      ∃ p, PrimeNat p ∧ 2 < p ∧ a = p+2 := by
  constructor
  · intro hm
    by_cases h1 : a = 1
    · exact Or.inl h1
    by_cases h3 : a = 3
    · exact Or.inr (Or.inl h3)
    have h2 : a ≠ 2 := by
      intro he
      subst a
      exact centered_two_rejected hn (by omega) hc hm
    have ha4 : 4 ≤ a := by omega
    let d := a-2
    have hd2 : 2 ≤ d := by omega
    obtain ⟨q,hq,hqd⟩ := exists_prime_dvd (a:=d) (by omega)
    have hqle := Nat.le_of_dvd (by omega : 0 < d) hqd
    have hq2 : q ≠ 2 := by
      intro he
      subst q
      have hd := Nat.dvd_add hqd (Nat.dvd_refl 2)
      have he : d+2=a := by omega
      rw [he] at hd
      exact anchored_prime_reject ha (by omega) prime_two
        (centered_two_dvd_n (by omega) (by omega) hc) hd hm
    have hqgt : 2 < q := by have := hq.1; omega
    by_cases hqe : q = d
    · exact Or.inr (Or.inr ⟨q,hq,hqgt,by omega⟩)
    have hql : q+2 < a := by omega
    have hqsel := centered_shift_prime_selected hq hqgt (by omega : q+2 ≤ B) hn hc
    have hqna := Nat.dvd_sub (hc q hq (by omega)) hqd
    have hqnb := Nat.dvd_sub (hc q hq (by omega)) (Nat.dvd_refl q)
    rw [show n-2-d = n-a by omega] at hqna
    rw [show n-2-q = n-(q+2) by omega] at hqnb
    exact False.elim (reject_from_owner (by omega) hql hqsel hq hqna hqnb hm)
  · intro h
    rcases h with h1 | h3 | ⟨p,hp,hp2,he⟩
    · subst a
      simp [scan]
    · subst a
      exact centered_three_selected hn (by omega) hc
    · subst a
      exact centered_shift_prime_selected hp hp2 hab hn hc

theorem centered_rough_spectrum {n B a : Nat} (hn : B < n)
    (hB : 4 ≤ B) (ha : 0 < a) (hab : a ≤ B) (hc : CenterTwo n B) :
    (a ∈ scan true n a ∧ Rough PrimeNat n a) ↔ a=1 ∨ a=3 := by
  constructor
  · intro ⟨hm,hr⟩
    rcases (centered_two_spectrum hn hB ha hab hc).mp hm with h1 | h3 | ⟨p,hp,hp2,he⟩
    · exact Or.inl h1
    · exact Or.inr h3
    · have hd := Nat.dvd_sub (hc p hp (by omega)) (Nat.dvd_refl p)
      rw [show n-2-p=n-a by omega] at hd
      exact False.elim (hr p hp (by omega) hd)
  · intro he
    refine ⟨(centered_two_spectrum hn hB ha hab hc).mpr (by rcases he with h|h <;> simp [h]),?_⟩
    intro q hq hqa hd
    rcases he with h1 | h3
    · have := hq.1
      omega
    · have h := Nat.dvd_sub (hc q hq (by omega)) hd
      rw [show n-2-(n-a)=1 by omega] at h
      have hl := Nat.le_of_dvd (by decide : 0 < (1:Nat)) h
      have := hq.1
      omega

theorem zero_root_recovers {n B p : Nat} (hn : B < n) (hB : 4 ≤ B)
    (hc : CenterTwo n B) (hp : PrimeNat p) (hp2 : 2 < p) (hle : p+2 ≤ B) :
    n%p = 2 ∧ FirstBlock n p 2 ∧ p+2 ∈ scan true n (p+2) := by
  have hd := hc p hp (by omega)
  obtain ⟨k,hk⟩ := hd
  have he : n=2+p*k := by omega
  have hmod : n%p=2 := by
    rw [he,Nat.add_mod]
    simp [Nat.mod_eq_of_lt hp2]
  refine ⟨hmod,⟨by omega,by decide,0,by omega,?_,by omega⟩,
    centered_shift_prime_selected hp hp2 hle hn hc⟩
  rw [hmod]
  exact hc 2 prime_two (by omega)

theorem convention_control :
    scan true 212 7 = [7,5,3,1,0] ∧ scan false 212 7 = [3,2,1] := by decide

#print axioms prime_two
#print axioms anchored_prime_reject
#print axioms centered_two_rejected
#print axioms centered_three_selected
#print axioms centered_shift_prime_selected
#print axioms reject_from_owner
#print axioms centered_two_spectrum
#print axioms centered_rough_spectrum
#print axioms zero_root_recovers
#print axioms convention_control
end ErdosGen.Depth460
