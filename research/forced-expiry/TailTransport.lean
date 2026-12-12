import Expiry

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.Expiry

/-- Exact interval sum, with inclusive lower offset A and length L. -/
def slice (f : Nat → Rat) (A : Nat) : Nat → Rat
  | 0 => 0
  | L+1 => slice f A L + f (A+L)

theorem slice_head (f : Nat → Rat) (A L : Nat) :
    slice f A (L+1)=f A+slice f (A+1) L := by
  induction L with
  | zero => simp [slice,Rat.zero_add,Rat.add_zero]
  | succ L ih =>
    change slice f A (L+1)+f (A+(L+1)) =
      f A+(slice f (A+1) L+f (A+1+L))
    rw [ih,show A+(L+1)=A+1+L by omega,Rat.add_assoc]

theorem slice_congr {f g : Nat → Rat} {A L : Nat}
    (h : ∀ d, A≤d → d<A+L → f d=g d) : slice f A L=slice g A L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [slice,slice,ih (fun d ha hb => h d ha (by omega)),
      h (A+L) (by omega) (by omega)]

theorem slice_nonneg {f : Nat → Rat} {A L : Nat}
    (h : ∀ d, A≤d → d<A+L → 0≤f d) : 0≤slice f A L := by
  induction L with
  | zero => exact Rat.le_refl
  | succ L ih =>
    have hh := add_le_add (ih (fun d ha hb => h d ha (by omega)))
      (h (A+L) (by omega) (by omega))
    simpa only [slice,Rat.zero_add] using hh

/-- Aligned old terms equal new terms plus the exact prime-expiry bill. -/
theorem slice_balance (n A L : Nat) :
    slice (term (n+1)) (A+1) L + slice (loss n) A L =
      slice (shifted n) A L := by
  induction L with
  | zero => simp [slice,Rat.zero_add]
  | succ L ih =>
    simp only [slice]
    rw [show A+1+L=A+L+1 by omega]
    calc
      _ = (slice (term (n+1)) (A+1) L+slice (loss n) A L)+
          (term (n+1) (A+L+1)+loss n (A+L)) := by ac_rfl
      _ = _ := by rw [ih,align_cell]

/-- Aging on a band uses only its telescoping reciprocal boundary. -/
theorem slice_aging {n A : Nat} (hA : 0<A) (L : Nat) :
    slice (shifted n) A L≤slice (term n) A L ∧
    slice (term n) A L+recip (A+L)≤slice (shifted n) A L+recip A := by
  induction L with
  | zero => simp [slice,Rat.zero_add]
  | succ L ih =>
    change slice (shifted n) A L+shifted n (A+L)≤
      slice (term n) A L+term n (A+L) ∧
      (slice (term n) A L+term n (A+L))+recip (A+(L+1))≤
      (slice (shifted n) A L+shifted n (A+L))+recip A
    rw [show A+(L+1)=A+L+1 by omega]
    cases h : roughB (n-(A+L)) (A+L) with
    | false =>
      simp only [term,shifted,h,Bool.false_eq_true,ite_false,Rat.add_zero]
      exact ⟨ih.1,Rat.le_trans (Rat.add_le_add_left.mpr
        (recip_antitone (by omega) (by omega))) ih.2⟩
    | true =>
      simp only [term,shifted,h,ite_true]
      refine ⟨add_le_add ih.1 (recip_antitone (by omega) (by omega)),?_⟩
      calc
        _ ≤ (slice (shifted n) A L+recip A)+recip (A+L+1) :=
          Rat.add_le_add_right.mpr ih.2
        _ = _ := by ac_rfl

def tail (n A : Nat) : Rat :=
  slice (term n) A (cutoff n+1-A)

def tailBill (n A : Nat) : Rat :=
  slice (loss (n-1)) A (cutoff n-A)

/-- A fixed low-age cutoff and moving strict square-root upper cutoff.
The only additional upper-side contribution is the entering term at A. -/
theorem tail_step_exact {n A : Nat} (hn : 2≤n) (hA : 0<A)
    (hband : A≤cutoff n) :
    tail (n+1) A ≤ tail n A+recip A ∧
    tail n A ≤ tail (n+1) A+tailBill (n+1) A+recip A := by
  have hc := cutoff_succ (by omega : 1≤n)
  let L := cutoff (n+1)-A
  have hnew : tail (n+1) A =
      term (n+1) A+slice (term (n+1)) (A+1) L := by
    unfold tail
    rw [show cutoff (n+1)+1-A=L+1 by dsimp [L]; omega,slice_head]
  have hbill : tailBill (n+1) A=slice (loss n) A L := by
    unfold tailBill
    rw [show n+1-1=n by omega]
  have hlen : cutoff n+1-A=L ∨ cutoff n+1-A=L+1 := by
    dsimp [L]; omega
  have hslice : slice (term n) A L≤tail n A ∧
      tail n A≤slice (term n) A L+recip (A+L) := by
    rcases hlen with he|he
    · unfold tail
      rw [he]
      refine ⟨Rat.le_refl,?_⟩
      have hh : slice (term n) A L+0≤slice (term n) A L+recip (A+L) :=
        Rat.add_le_add_left.mpr (recip_nonneg (by omega))
      simpa only [Rat.add_zero] using hh
    · unfold tail
      rw [he,slice]
      have hh : slice (term n) A L+0≤slice (term n) A L+term n (A+L) :=
        Rat.add_le_add_left.mpr (term_nonneg n _ (by omega))
      exact ⟨by simpa only [Rat.add_zero] using hh,
        Rat.add_le_add_left.mpr (term_le_recip n _ (by omega))⟩
  have hbal := slice_balance n A L
  have hage := slice_aging (n:=n) hA L
  have hnon := slice_nonneg (f:=loss n) (A:=A) (L:=L)
    (fun d _ _ => loss_nonneg n d)
  have hmoved : slice (term (n+1)) (A+1) L≤slice (shifted n) A L := by
    have hh : slice (term (n+1)) (A+1) L+0≤
        slice (term (n+1)) (A+1) L+slice (loss n) A L :=
      Rat.add_le_add_left.mpr hnon
    rw [hbal,Rat.add_zero] at hh
    exact hh
  rw [hnew,hbill]
  constructor
  · calc
      _ ≤ recip A+slice (term (n+1)) (A+1) L :=
        Rat.add_le_add_right.mpr (term_le_recip _ _ hA)
      _ ≤ recip A+slice (shifted n) A L := Rat.add_le_add_left.mpr hmoved
      _ ≤ recip A+slice (term n) A L := Rat.add_le_add_left.mpr hage.1
      _ ≤ recip A+tail n A := Rat.add_le_add_left.mpr hslice.1
      _ = _ := Rat.add_comm _ _
  · calc
      _ ≤ slice (term n) A L+recip (A+L) := hslice.2
      _ ≤ slice (shifted n) A L+recip A := hage.2
      _ = (slice (term (n+1)) (A+1) L+slice (loss n) A L)+recip A :=
        by rw [hbal]
      _ ≤ _ := by
        have hh : 0≤term (n+1) A := term_nonneg _ _ hA
        have hh' : 0+((slice (term (n+1)) (A+1) L+slice (loss n) A L)+recip A)≤
            term (n+1) A+((slice (term (n+1)) (A+1) L+slice (loss n) A L)+recip A) :=
          Rat.add_le_add_right.mpr hh
        rw [Rat.zero_add] at hh'
        exact Rat.le_trans hh' (by
          rw [← Rat.add_assoc,← Rat.add_assoc]
          exact Rat.le_refl)

/-- A distinct list of primes cannot consume the same prime factor twice. -/
theorem distinct_prime_coprime {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p≠q) : Nat.Coprime p q := by
  unfold Nat.Coprime
  rcases hp.2 _ (Nat.gcd_dvd_left p q) with he|he
  · exact he
  · have hd := Nat.gcd_dvd_right p q
    rw [he] at hd
    rcases hq.2 p hd with h|h
    · have := hp.1; omega
    · contradiction

theorem coprime_prod' {q : Nat} {ps : List Nat}
    (h : ∀ p∈ps, Nat.Coprime q p) : Nat.Coprime q ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons]
    exact (h p (by simp)).mul_right (ih (fun r hr => h r (by simp [hr])))

theorem distinct_product_dvd {ps : List Nat} {m : Nat}
    (hc : ps.Pairwise Nat.Coprime) (hd : ∀ p∈ps, p∣m) : ps.prod∣m := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.pairwise_cons] at hc
    rw [List.prod_cons]
    exact (coprime_prod' hc.1).mul_dvd_of_dvd_of_dvd
      (hd p (by simp)) (ih hc.2 (fun r hr => hd r (by simp [hr])))

theorem pow_len_le_prod {A : Nat} {ps : List Nat}
    (h : ∀ p∈ps, A≤p) : A^ps.length≤ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons,Nat.pow_succ,List.prod_cons,Nat.mul_comm p]
    exact Nat.mul_le_mul (ih (fun r hr => h r (by simp [hr]))) (h p (by simp))

def expiredList (n A L : Nat) : List Nat :=
  (List.range' (A+1) L).filter (expires (n+1))

theorem expired_mem {n A L p : Nat} (hp : p∈expiredList n A L) :
    A+1≤p ∧ p<A+1+L ∧ expires (n+1) p=true := by
  obtain ⟨hr,he⟩ := List.mem_filter.mp hp
  obtain ⟨i,hi,hp⟩ := List.mem_range'.mp hr
  exact ⟨by omega,by omega,he⟩

theorem expired_prime_dvd {n A L : Nat} (hA : 0<A) (hL : A+L≤n)
    {p : Nat} (hp : p∈expiredList n A L) : Prime p ∧ p∣n+1 := by
  obtain ⟨hlo,hhi,he⟩ := expired_mem hp
  have hh := (expires_iff (n:=n+1) (by omega) (by omega)).mp he
  exact ⟨hh.1,hh.2.1⟩

/-- Height certificate: the product of all distinct expired primes
on a band divides the new endpoint. No probabilistic assumption. -/
theorem expired_height {n A L : Nat} (hA : 0<A) (hL : A+L≤n) :
    (A+1)^(expiredList n A L).length≤n+1 := by
  let ps := expiredList n A L
  have hp : ∀ p∈ps, Prime p ∧ p∣n+1 :=
    fun p h => expired_prime_dvd hA hL h
  have hpair : ps.Pairwise (fun p q => p<q) :=
    (List.pairwise_lt_range' (s:=A+1) (n:=L)).filter _
  have hcop : ps.Pairwise Nat.Coprime := by
    rw [List.pairwise_iff_getElem] at hpair ⊢
    intro i j hi hj hij
    exact distinct_prime_coprime (hp _ (List.getElem_mem hi)).1
      (hp _ (List.getElem_mem hj)).1 (by have hh := hpair i j hi hj hij; omega)
  have hd := distinct_product_dvd hcop (fun p h => (hp p h).2)
  exact Nat.le_trans (pow_len_le_prod (fun p h => (expired_mem h).1))
    (Nat.le_of_dvd (by omega : 0<n+1) hd)

theorem expired_count {n A L H : Nat} (hA : 0<A) (hL : A+L≤n)
    (hheight : n+1<(A+1)^(H+1)) :
    (expiredList n A L).length≤H := by
  have hp := expired_height hA hL
  by_cases hh : (expiredList n A L).length≤H
  · exact hh
  · have hl := Nat.pow_le_pow_right (show 0<A+1 by omega)
      (show H+1≤(expiredList n A L).length by omega)
    omega

theorem slice_loss_list (n A L : Nat) :
    slice (loss n) A L = ((expiredList n A L).map recip).sum := by
  induction L generalizing A with
  | zero => rfl
  | succ L ih =>
    rw [slice_head]
    unfold expiredList
    rw [List.range'_succ]
    change loss n A+slice (loss n) (A+1) L =
      ((((A+1) :: List.range' (A+1+1) L).filter (expires (n+1))).map recip).sum
    rw [List.filter_cons,ih]
    unfold expiredList loss
    cases he : expires (n+1) (A+1) <;> simp [Rat.zero_add]

theorem sum_le_len {xs : List Nat} {f : Nat → Rat} {c : Rat}
    (h : ∀ x∈xs, f x≤c) : (xs.map f).sum≤(xs.length : Rat)*c := by
  induction xs with
  | nil =>
    change (0:Rat)≤0*c
    rw [Rat.zero_mul]
    exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.add_mul]
    change f x+(xs.map f).sum≤(xs.length:Rat)*c+1*c
    rw [Rat.one_mul,Rat.add_comm ((xs.length:Rat)*c) c]
    exact add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem slice_bill_height {n A L H : Nat} (hA : 0<A) (hL : A+L≤n)
    (hheight : n+1<(A+1)^(H+1)) :
    slice (loss n) A L≤(H:Rat)*recip (A+1) := by
  rw [slice_loss_list]
  have hb := sum_le_len (xs:=expiredList n A L) (f:=recip) (c:=recip (A+1))
    (fun p hp => recip_antitone (by omega) (expired_mem hp).1)
  exact Rat.le_trans hb (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (expired_count hA hL hheight))
    (recip_nonneg (by omega)))

def stepBudget (A H : Nat) : Rat := (H:Rat)*recip (A+1)+recip A

theorem budget_ge_recip {A H : Nat} (hA : 0<A) :
    recip A≤stepBudget A H := by
  have hn : 0≤(H:Rat)*recip (A+1) := by
    have hh := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_nonneg (a:=H))
      (recip_nonneg (by omega : 0<A+1))
    rwa [Rat.zero_mul] at hh
  unfold stepBudget
  have hh : 0+recip A≤(H:Rat)*recip (A+1)+recip A :=
    Rat.add_le_add_right.mpr hn
  simpa only [Rat.zero_add] using hh

/-- PURE local tail transport without the upper-band analytic sieve. -/
theorem tail_step_height {n A H : Nat} (hn : 2≤n) (hA : 0<A)
    (hband : A≤cutoff n) (hheight : n+1<(A+1)^(H+1)) :
    tail (n+1) A≤tail n A+stepBudget A H ∧
    tail n A≤tail (n+1) A+stepBudget A H := by
  have hs := tail_step_exact hn hA hband
  have hcut : cutoff (n+1)≤n := by
    have hh := (strict_cutoff_iff (n:=n+1) (by omega)).mp
      (show cutoff (n+1)≤cutoff (n+1) from Nat.le_refl _)
    by_cases he : cutoff (n+1)≤n
    · exact he
    · have h' := Nat.mul_self_le_mul_self (show n+1≤cutoff (n+1) by omega)
      have h'' : n+1≤(n+1)*(n+1) := by
        simpa using Nat.mul_le_mul_left (n+1) (show 1≤n+1 by omega)
      omega
  have hband' : A≤cutoff (n+1) := Nat.le_trans hband (cutoff_succ (by omega)).1
  have hb : tailBill (n+1) A≤(H:Rat)*recip (A+1) := by
    unfold tailBill
    rw [show n+1-1=n by omega]
    exact slice_bill_height hA (by omega) hheight
  refine ⟨Rat.le_trans hs.1 (Rat.add_le_add_left.mpr (budget_ge_recip hA)),?_⟩
  exact Rat.le_trans hs.2 (by
    unfold stepBudget
    rw [← Rat.add_assoc]
    exact Rat.add_le_add_right.mpr (Rat.add_le_add_left.mpr hb))

/-- Drift is an exact finite rational budget, with no logarithms. -/
def drift (A H : Nat) : Nat → Rat
  | 0 => 0
  | h+1 => drift A H h+stepBudget A H

theorem drift_eq (A H h : Nat) :
    drift A H h=(h:Rat)*stepBudget A H := by
  induction h with
  | zero => change (0:Rat)=0*stepBudget A H; rw [Rat.zero_mul]
  | succ h ih =>
    rw [drift,ih,Rat.natCast_add,Rat.add_mul]
    change (h:Rat)*stepBudget A H+stepBudget A H =
      (h:Rat)*stepBudget A H+1*stepBudget A H
    rw [Rat.one_mul]

/-- Uniform two-sided height-controlled stability for the full forced
tail, for any finite number of steps at the same cutoff A. -/
theorem tail_block_height {n A H h : Nat} (hn : 2≤n) (hA : 0<A)
    (hband : A≤cutoff n) (hheight : n+h<(A+1)^(H+1)) :
    tail (n+h) A≤tail n A+drift A H h ∧
    tail n A≤tail (n+h) A+drift A H h := by
  induction h with
  | zero => simp [drift,Rat.add_zero]
  | succ h ih =>
    have hi := ih (by omega)
    have hband' : A≤cutoff (n+h) := by
      have hs := (strict_cutoff_iff (n:=n) (by omega)).mp hband
      exact (strict_cutoff_iff (by omega)).mpr (by omega)
    have hs := tail_step_height (n:=n+h) (by omega) hA hband' (by omega : n+h+1<(A+1)^(H+1))
    change tail (n+h+1) A≤tail n A+(drift A H h+stepBudget A H) ∧
      tail n A≤tail (n+h+1) A+(drift A H h+stepBudget A H)
    constructor
    · calc
        _ ≤ tail (n+h) A+stepBudget A H := hs.1
        _ ≤ (tail n A+drift A H h)+stepBudget A H := Rat.add_le_add_right.mpr hi.1
        _ = _ := Rat.add_assoc _ _ _
    · calc
        _ ≤ tail (n+h) A+drift A H h := hi.2
        _ ≤ (tail (n+h+1) A+stepBudget A H)+drift A H h := Rat.add_le_add_right.mpr hs.2
        _ = _ := by ac_rfl

theorem prefix_slice (f : Nat → Rat) (A L : Nat) (hA : 0<A) :
    psum f (A-1+L)=psum f (A-1)+slice f A L := by
  induction L with
  | zero => simp [slice,Rat.add_zero]
  | succ L ih =>
    rw [show A-1+(L+1)=A-1+L+1 by omega,psum,ih,slice]
    rw [show A-1+L+1=A+L by omega,Rat.add_assoc]

def low (n A : Nat) : Rat := weight n (A-1)

theorem split_weight {n A : Nat} (hA : 0<A) (hb : A≤cutoff n) :
    strictWeight n=low n A+tail n A := by
  unfold strictWeight low tail weight
  have h := prefix_slice (term n) A (cutoff n+1-A) hA
  rwa [show A-1+(cutoff n+1-A)=cutoff n by omega] at h

/-- The complete strict cost on a block is squeezed by the actual
lower part at that endpoint plus a single synchronized tail sample.
This certifies the finite input to a block-minimum criterion. -/
theorem synchronized_sample {n A H h : Nat} (hn : 2≤n) (hA : 0<A)
    (hb : A≤cutoff n) (hh : n+h<(A+1)^(H+1)) :
    strictWeight (n+h)≤low (n+h) A+tail n A+drift A H h ∧
    low (n+h) A+tail n A≤strictWeight (n+h)+drift A H h := by
  have hs := tail_block_height hn hA hb hh
  have hb' : A≤cutoff (n+h) :=
    (strict_cutoff_iff (by omega)).mpr (by
      have h := (strict_cutoff_iff (n:=n) (by omega)).mp hb
      omega)
  rw [split_weight hA hb']
  exact ⟨by rw [Rat.add_assoc]; exact Rat.add_le_add_left.mpr hs.1,
    by rw [Rat.add_assoc]; exact Rat.add_le_add_left.mpr hs.2⟩

/-- Exact arithmetic positive / falsifier / boundary controls. -/
theorem expiry_band_controls :
    expiredList 29 1 4=[2,3,5] ∧
    expiredList 29 3 2=[5] ∧
    expiredList 14 4 1=[] ∧
    expiredList 30 1 4=[] ∧
    expiredList 29 5 0=[] := by decide

/-- Direction relevant for pointwise lower bounds: forward growth of
the high-age tail costs at most one entering reciprocal per step.
No restriction on the arithmetic height or the expiry bill is needed. -/
theorem forward_tail_growth {n A h : Nat} (hn : 2≤n) (hA : 0<A)
    (hb : A≤cutoff n) :
    tail (n+h) A≤tail n A+(h:Rat)*recip A := by
  induction h with
  | zero =>
    change tail n A≤tail n A+0*recip A
    rw [Rat.zero_mul,Rat.add_zero]
    exact Rat.le_refl
  | succ h ih =>
    have hb' : A≤cutoff (n+h) :=
      (strict_cutoff_iff (by omega)).mpr (by
        have h := (strict_cutoff_iff (n:=n) (by omega)).mp hb
        omega)
    have hs := (tail_step_exact (n:=n+h) (by omega) hA hb').1
    calc
      tail (n+(h+1)) A ≤ tail (n+h) A+recip A := by
        rw [show n+(h+1)=n+h+1 by omega]
        exact hs
      _ ≤ (tail n A+(h:Rat)*recip A)+recip A :=
        Rat.add_le_add_right.mpr ih
      _ = tail n A+((h+1:Nat):Rat)*recip A := by
        rw [Rat.natCast_add,Rat.add_mul]
        change _ = tail n A+((h:Rat)*recip A+1*recip A)
        rw [Rat.one_mul,Rat.add_assoc]

/-- Finite averaged witness. To force a large tail at n it suffices
to find one high future tail; expiry is harmless in this direction. -/
theorem forward_witness {n A h : Nat} {C : Rat}
    (hn : 2≤n) (hA : 0<A) (hb : A≤cutoff n)
    (hw : C+(h:Rat)*recip A≤tail (n+h) A) : C≤tail n A := by
  exact Rat.add_le_add_right.mp (Rat.le_trans hw (forward_tail_growth hn hA hb))

#print axioms slice_balance
#print axioms slice_aging
#print axioms tail_step_exact
#print axioms distinct_product_dvd
#print axioms expired_height
#print axioms expired_count
#print axioms slice_loss_list
#print axioms slice_bill_height
#print axioms tail_step_height
#print axioms drift_eq
#print axioms tail_block_height
#print axioms split_weight
#print axioms synchronized_sample
#print axioms expiry_band_controls
#print axioms forward_tail_growth
#print axioms forward_witness

end Erdos460.Expiry
