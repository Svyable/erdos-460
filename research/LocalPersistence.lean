import research.IntermediateLoss
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial

open Finset Filter
namespace Erdos460.IntermediateLoss

private def band (X : ℕ) := (16*X).primesLE \ X.primesLE

private theorem band_mem {X p : ℕ} (hp : p ∈ band X) :
    p.Prime ∧ X < p ∧ p ≤ 16*X := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hp
  obtain ⟨l,pr⟩ := Nat.mem_primesLE.mp a
  exact ⟨pr,lt_of_not_ge fun e => b (Nat.mem_primesLE.mpr ⟨e,pr⟩),l⟩

/-- We only need the elementary Chebyshev bounds on a fixed-ratio band. -/
theorem band_supply :
    ∃ N : ℕ, ∀ B ≥ N, ∀ X : ℕ, X = 2^B → 5*X ≤ (band X).card * B := by
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨x,hx⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le lp)
  obtain ⟨a,ha⟩ := exists_nat_gt x
  refine ⟨a+4,?_⟩
  intro B hB X eq
  have big : B < X := by rw [eq]; exact Nat.lt_two_pow_self
  have four : (4:ℝ) ≤ B := by exact_mod_cast (show 4 ≤ B by omega)
  have xl : Real.log X = (B:ℝ) * Real.log 2 := by
    rw [eq,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have yl : Real.log ((16*X:ℕ):ℝ) = ((B:ℝ)+4)*Real.log 2 := by
    rw [show 16*X=2^(B+4) by rw [pow_add,← eq]; ring]
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_ofNat]
  have up := hx (X:ℝ) (ha.le.trans (Nat.cast_le.mpr (by omega)))
  rw [Nat.floor_natCast,xl,show Real.log 4 = 2 * Real.log 2 by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num] at up
  have bp : (0:ℝ) < B := by linarith
  rw [le_div_iff₀ (by positivity)] at up
  have upper : (X.primeCounting:ℝ) * B ≤ 3*X := by
    apply le_of_mul_le_mul_right _ lp
    linarith only [up]
  have low := Chebyshev.pi_ge_of_four_le (n := 16*X) (by omega)
  rw [yl,div_le_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat] at low
  have lower : (16:ℝ)*X ≤ ((16*X).primeCounting:ℝ) * ((B:ℝ)+4) := by
    apply le_of_mul_le_mul_right _ lp
    linarith only [low]
  have counts : (band X).card + X.primeCounting = (16*X).primeCounting := by
    unfold band
    rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting]
    exact card_sdiff_add_card_eq_card (Nat.primesLE_mono (by omega))
  have result : (5:ℝ)*X ≤ ((band X).card:ℝ)*B := by
    have less := mul_le_mul_of_nonneg_left four
      (by positivity : (0:ℝ) ≤ (16*X).primeCounting)
    rw [← counts,Nat.cast_add] at lower less
    linarith only [upper,lower,less]
  exact_mod_cast result

private theorem harmonic_blocks (u v : ℕ) :
    (v:ℝ)/2 ≤ ∑ k ∈ Ioc (2^u : ℕ) (2^(u+v)), 1/(k:ℝ) := by
  induction v with
  | zero => simp
  | succ v ih =>
    let M := 2^(u+v)
    have hp : 0 < M := by unfold M; positivity
    have split : Ioc (2^u : ℕ) (2^(u+(v+1))) = Ioc (2^u : ℕ) M ∪ Ioc M (2*M) := by
      have le : 2^u ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
      rw [← Nat.add_assoc,pow_succ,mul_comm _ 2]
      change Ioc (2^u : ℕ) (2*M) = _
      ext k
      simp only [mem_Ioc,mem_union]
      omega
    have dis : Disjoint (Ioc (2^u : ℕ) M) (Ioc M (2*M)) := by
      rw [disjoint_left]
      intro k a b
      exact (not_lt_of_ge (mem_Ioc.mp a).2) (mem_Ioc.mp b).1
    have half : (1:ℝ)/2 ≤ ∑ k ∈ Ioc M (2*M), 1/(k:ℝ) := by
      calc
        _ = ∑ _k ∈ Ioc M (2*M), 1/((2*M:ℕ):ℝ) := by
          rw [sum_const,Nat.card_Ioc,show 2*M-M=M by omega,nsmul_eq_mul]
          push_cast
          field_simp
        _ ≤ _ := by
          apply sum_le_sum
          intro k a
          obtain ⟨l,r⟩ := mem_Ioc.mp a
          have kp := hp.trans l
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast r)
    rw [split,sum_union dis,Nat.cast_add,Nat.cast_one]
    change (v:ℝ) / 2 ≤ ∑ k ∈ Ioc (2^u : ℕ) M, 1/(k:ℝ) at ih
    linarith only [ih,half]

private def packet (X u : ℕ) := band X ×ˢ Ioc (2^u) (2^(u+u))

private theorem packet_mass {D X B u : ℕ} (dd : 128 ≤ D) (up : 0 < u)
    (xp : 0 < X) (eq : B = 2*D*u) (supply : 5*X ≤ (band X).card * B) :
    1 / (16*(D:ℝ)) ≤ ∑ z ∈ packet X u, 1 / ((z.2*z.1+1:ℕ):ℝ) := by
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have lb : (5:ℝ)*X ≤ ((band X).card:ℝ) * (2*D*u : ℝ) := by
    rw [eq] at supply
    exact_mod_cast supply
  calc
    _ ≤ ((band X).card:ℝ) * (((u:ℝ)/2) / (17*X)) := by
      field_simp
      nlinarith [show (0:ℝ) < X by positivity]
    _ = ∑ _p ∈ band X, ((u:ℝ)/2) / (17*X) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      unfold packet
      rw [sum_product]
      apply sum_le_sum
      intro p a
      have pl := (band_mem a).2.2
      apply le_trans (div_le_div_of_nonneg_right (harmonic_blocks u u)
        (by positivity : (0:ℝ) ≤ 17*X))
      rw [sum_div]
      apply sum_le_sum
      intro k b
      have kp : 0 < k := lt_trans (by positivity) (mem_Ioc.mp b).1
      change 1/(k:ℝ)/(17*X) ≤ 1/((k*p+1:ℕ):ℝ)
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show k*p+1 ≤ k*(17*X) by
        have := Nat.mul_le_mul_left k pl
        nlinarith)

private theorem packet_injective {X u Q : ℕ} (small : 2^(u+u) ≤ X)
    (tall : 16*X*X < Q) :
    Set.InjOn (fun z : ℕ × ℕ => Q-z.2*z.1) (packet X u : Set (ℕ × ℕ)) := by
  rintro ⟨p,k⟩ a ⟨q,l⟩ b e
  obtain ⟨ap,ak⟩ := mem_product.mp a
  obtain ⟨bq,bl⟩ := mem_product.mp b
  obtain ⟨pr,px,pl⟩ := band_mem ap
  obtain ⟨_,qx,ql⟩ := band_mem bq
  have kx : k ≤ X := (mem_Ioc.mp ak).2.trans small
  have lx : l ≤ X := (mem_Ioc.mp bl).2.trans small
  have lp : 0 < l := lt_trans (by positivity) (mem_Ioc.mp bl).1
  have kt := (Nat.mul_le_mul pl kx).trans_lt tall
  have lt := (Nat.mul_le_mul ql lx).trans_lt tall
  change Q-k*p = Q-l*q at e
  rw [mul_comm p k] at kt
  rw [mul_comm q l] at lt
  have same : k*p = l*q := by omega
  have div : p ∣ l*q := by rw [← same]; exact dvd_mul_left p k
  have pq : p = q := by
    rcases pr.dvd_mul.mp div with u|u
    · have := Nat.le_of_dvd lp u
      omega
    · exact (((band_mem bq).1.dvd_iff_eq pr.ne_one).mp u).symm
  subst q
  have kl := Nat.eq_of_mul_eq_mul_right pr.pos same
  rw [kl]

/-- A single forced root supports a fixed amount of LocalLink mass
past any fixed multiple of the binary height. The children are rejected
in both scans, cannot use Shared even with arbitrary parents, and each
has a small prime divisor. -/
theorem persistent_local (D M N : ℕ) (dd : 128 ≤ D) :
    ∃ n H : ℕ, N < n ∧ 0 < H ∧ n ≤ 2^H ∧ n-1 ∈ roughSet n ∧
      ∃ S : Finset ℕ, 1/(16*(D:ℝ)) ≤ weight n S ∧
        ∀ m ∈ S, m ∈ Ico 1 n ∧ M*H < n-m ∧
          LocalLink n H {n-1} m ∧ (∀ h K : ℕ, n ≤ 2^h → 0 < K → ∀ U : Finset ℕ,
            U ⊆ Ico 1 n → ¬ Shared K n h U m) ∧
          (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q^D ≤ n-m) ∧
          (∀ b A, Greedy b n A → m ∉ A) ∧ m ∉ roughSet n := by
  classical
  obtain ⟨T,prime_count⟩ := band_supply
  let u := T + 40*M + N + 1
  let B := 2*D*u
  let X : ℕ := 2^B
  let H := 40*X
  let Q := primorial (16*X) * 2^(4*X)
  have up : 0 < u := by unfold u; omega
  have ub : u+u ≤ B := by unfold B; nlinarith
  have bx : B < X := Nat.lt_two_pow_self
  have xp : 0 < X := by omega
  have hp : 0 < H := by unfold H; omega
  have small : 2^(u+u) ≤ X := Nat.pow_le_pow_right (by decide) ub
  have bottom : 2^(4*X) ≤ Q := by
    exact Nat.le_mul_of_pos_left _ (primorial_pos _)
  have tall : 16*X*X < Q := by
    apply lt_of_lt_of_le _ bottom
    have eq : 16*X*X = 2^(4+B+B) := by
      rw [pow_add,pow_add]
      unfold X
      ring
    rw [eq]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
  have height : Q+1 ≤ 2^H := by
    have bound : Q ≤ 2^(2*(16*X)+4*X) := by
      rw [pow_add,pow_mul]
      exact Nat.mul_le_mul_right _ (primorial_le_four_pow _)
    have lt : 2*(16*X)+4*X < H := by unfold H; omega
    exact bound.trans_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr lt)
  have large : X ≤ Q := by nlinarith
  have root : Q ∈ roughSet (Q+1) := by
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),Or.inr ?_⟩
    intro p pr _
    have := pr.two_le
    omega
  let f := fun z : ℕ × ℕ => Q-z.2*z.1
  refine ⟨Q+1,H,by unfold u at ub; omega,hp,height,?_,(packet X u).image f,?_,?_⟩
  · simpa using root
  · unfold weight
    have inj : Set.InjOn f (packet X u : Set (ℕ × ℕ)) := packet_injective small tall
    rw [sum_image inj]
    have pc := prime_count B (by unfold u at ub; omega) X rfl
    apply le_trans (packet_mass dd up xp rfl pc)
    apply sum_le_sum
    intro z a
    obtain ⟨l,r⟩ := mem_product.mp a
    have bound := (Nat.mul_le_mul (band_mem l).2.2 ((mem_Ioc.mp r).2.trans small)).trans_lt tall
    rw [mul_comm z.1 z.2] at bound
    rw [show Q+1-f z = z.2*z.1+1 by unfold f; omega]
  · intro m a
    obtain ⟨⟨p,k⟩,z,rfl⟩ := mem_image.mp a
    obtain ⟨l,r⟩ := mem_product.mp z
    obtain ⟨pr,px,pl⟩ := band_mem l
    have kl : 2^u < k := (mem_Ioc.mp r).1
    have ku : k ≤ 2^(u+u) := (mem_Ioc.mp r).2
    have kx := ku.trans small
    have kp : 0 < k := lt_trans (by positivity) kl
    have km := (Nat.mul_le_mul pl kx).trans_lt tall
    rw [mul_comm p k] at km
    have prod : 0 < k*p := Nat.mul_pos kp pr.pos
    have div : ∀ q : ℕ, q.Prime → q ≤ 16*X → q ∣ Q :=
      fun q h e => dvd_mul_of_dvd_left (h.dvd_primorial_iff.mpr e) _
    have pm := Nat.dvd_sub (div p pr pl) (dvd_mul_left p k)
    have reject : ∀ b A, Greedy b (Q+1) A → Q-k*p ∉ A := by
      intro b A G h
      have cop := G.1.2 h (rough_forced G root) (show Q-k*p ≠ Q by omega)
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,pm,div p pr pl⟩ cop
    change Q-k*p ∈ Ico 1 (Q+1) ∧ _
    have age : Q+1-(Q-k*p) = k*p+1 := by omega
    simp only [f,Nat.add_sub_cancel]
    refine ⟨mem_Ico.mpr (by omega),?_,?_,?_,?_,reject,?_⟩
    · have aux : u < 2^u := Nat.lt_two_pow_self
      have big : 40*M ≤ k := by unfold u at aux kl; omega
      have e := Nat.mul_le_mul big px.le
      unfold H
      rw [age]
      nlinarith
    · refine ⟨Q,by simp,by omega,p,u+u,pr,pm,div p pr pl,?_,?_⟩
      · rw [age]
        apply le_trans _ ku
        by_contra! bad
        have v := Nat.mul_le_mul_right p (show k+1 ≤ (k*p+1)/p from bad)
        have w := Nat.div_mul_le_self (k*p+1) p
        have := pr.two_le
        nlinarith
      · rw [show Q+1-Q=1 by omega,max_self]
        have logp : B ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) px.le
        have a1 : 2*40*(u+u+1) ≤ B := by unfold B; nlinarith
        have e := Nat.mul_le_mul (a1.trans logp) px.le
        unfold H
        nlinarith
    · intro h K height' hk U valid edge
      have hh : 4*X < h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (lt_of_le_of_lt bottom (show Q < 2^h by omega))
      obtain ⟨t,b,lt,q,hr,d,e,g⟩ := edge
      have le : t ≤ Q+1 := by
        rcases mem_insert.mp b with b|b
        · omega
        · exact (mem_Ico.mp (valid b)).2.le
      have ql := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub e d)
      have qage : q ≤ k*p+1 := by omega
      have bound : h*(h+1) ≤ q := by
        apply le_trans _ g
        simpa only [one_mul,mul_one] using Nat.mul_le_mul
          (show 1 ≤ K from hk) (Nat.mul_le_mul_left (h*(h+1)) (le_max_left 1 (Q+1-t)))
      have e1 := Nat.mul_le_mul kx pl
      have hs := Nat.mul_le_mul hh.le (show 4*X ≤ h+1 by omega)
      nlinarith
    · have aux : u < 2^u := Nat.lt_two_pow_self
      obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
      have qk := Nat.le_of_dvd kp d
      have v := Nat.dvd_sub (div q hq (by omega)) (dvd_mul_of_dvd_left d p)
      refine ⟨q,hq,v,?_⟩
      rw [age]
      have pw : q^D ≤ X := by
        apply (Nat.pow_le_pow_left (qk.trans ku) D).trans
        unfold X
        rw [← pow_mul,show (u+u)*D=B by unfold B; ring]
      have := Nat.mul_le_mul_right p (show 1 ≤ k from kp)
      rw [one_mul] at this
      omega
    · obtain ⟨A,G⟩ := greedy_exists true (Q+1)
      exact fun h => reject true A G (rough_forced G h)

end Erdos460.IntermediateLoss
#print axioms Erdos460.IntermediateLoss.band_supply
#print axioms Erdos460.IntermediateLoss.persistent_local
