import research.AcquisitionFixedPoint

namespace Erdos460.Acquisition.SquareEscape

variable {n p : Nat} {S : Nat → Prop}

private theorem gap {a d : Nat} (ha : a ≤ d) (hd : d ≤ n) :
    Nat.Coprime (n-d) (n-a) ↔ Nat.Coprime (d-a) (n-a) := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm (d-a),
    ← Nat.gcd_sub_self_right (show n-d ≤ n-a by omega),
    show n-a-(n-d) = d-a by omega,
    ← Nat.gcd_sub_self_left (show d-a ≤ n-a by omega),
    show n-a-(d-a) = n-d by omega]

private theorem clear (G : Greedy n S)
    (cover : ∀ r, Prime r → r < p → r ∣ n)
    {a k : Nat} (sa : S a) (apos : 0 < a) (hk : 0 < k) (hlt : k < p) :
    Nat.Coprime k (n-a) := by
  have ha := ((G a).mp sa).1
  have ca := ((G a).mp sa).2
  apply (coprime_iff_no_common_prime hk).mpr
  intro r hr rd ra
  have rn := cover r hr (Nat.lt_of_le_of_lt (Nat.le_of_dvd hk rd) hlt)
  exact Nat.not_coprime_of_dvd_of_dvd hr.1 ra rn
      (ca 0 (by omega) (greedy_zero G (by omega)))

/-- The third positive selection occurs by p². -/
theorem escape (G : Greedy n S) (hp : Prime p) (hp3 : 3 ≤ p)
    (hn : p*p < n) (miss : ¬ p ∣ n)
    (cover : ∀ r, Prime r → r < p → r ∣ n) :
    ∃ d, p < d ∧ d ≤ p*p ∧ S d := by
  have hpp : p < p*p := by
    have := Nat.mul_le_mul_left p hp3
    omega
  have cp : Nat.Coprime p n := by
    apply (coprime_iff_no_common_prime (by omega : 0 < p)).mpr
    intro r hr rd
    rcases hp.2 r rd with h | h
    · have := hr.1; omega
    · exact h.symm ▸ miss
  have odd : p % 2 = 1 := by
    by_cases h : 2 ∣ p
    · rcases hp.2 2 h with he | he <;> omega
    · rw [Nat.dvd_iff_mod_eq_zero] at h
      omega
  apply Classical.byContradiction
  intro no
  apply no
  refine ⟨p*p,hpp,Nat.le_refl _,(G _).mpr ⟨hn,?_⟩⟩
  intro a ha sa
  apply (gap (Nat.le_of_lt ha) (Nat.le_of_lt hn)).mpr
  by_cases z : a = 0
  · subst a
    exact cp.mul_left cp
  have ap : a ≤ p := by
    apply Classical.byContradiction
    intro h
    exact no ⟨a,by omega,(Nat.le_of_lt ha),sa⟩
  have ca : Nat.Coprime a n := by
    exact (gap (Nat.zero_le a) (by omega : a ≤ n)).mp
      (((G a).mp sa).2 0 (by omega) (greedy_zero G (by omega)))
  have alt : a = 1 ∨ a = p := by
    by_cases u : a = 1
    · exact Or.inl u
    by_cases e : a = p
    · exact Or.inr e
    obtain ⟨r,hr,rd⟩ := prime_factor (by omega : 1 < a)
    have := Nat.le_of_dvd (by omega : 0 < a) rd
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd hr.1 rd
      (cover r hr (by omega)) ca)
  have c := clear G cover sa (by omega : 0 < a)
    (by omega : 0 < p-1) (by omega)
  rcases alt with e | e
  · subst a
    have c2 := clear G cover sa (by decide : 0 < 1) (by decide : 0 < 2) (by omega)
    have ch := clear G cover sa (by decide : 0 < 1)
      (by omega : 0 < (p+1)/2) (by omega)
    have plus := c2.mul_left ch
    rw [show 2*((p+1)/2) = p+1 by omega] at plus
    have id : (p-1)*(p+1) = p*p-1 := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    rw [← id]
    exact c.mul_left plus
  · subst a
    have c' : Nat.Coprime p (n-p) := by
      unfold Nat.Coprime
      rw [Nat.gcd_sub_self_right (by omega : p ≤ n)]
      exact cp
    rw [show p*p-p = p*(p-1) by rw [Nat.mul_sub,Nat.mul_one]]
    exact c'.mul_left c

end Erdos460.Acquisition.SquareEscape
#print axioms Erdos460.Acquisition.SquareEscape.escape

namespace Erdos460.Acquisition.SquareEscape

/-- Strict self-rough offsets in the core prime convention. -/
def Survives (n a : Nat) : Prop :=
  0 < a ∧ a < n ∧ ∀ r, Prime r → r ≤ a → ¬ r ∣ n-a

variable {n p q a : Nat}

structure Two (n p q : Nat) : Prop where
  left : Prime p
  right : Prime q
  lt : p < q
  bound : p*q < n
  mp : ¬ p ∣ n
  mq : ¬ q ∣ n
  cover : ∀ r, Prime r → r ≤ p*q → ¬ r ∣ n → r = p ∨ r = q

private theorem supports (H : Two n p q) (ha : Survives n a) (cut : a ≤ p*q)
    {r : Nat} (hr : Prime r) (rd : r ∣ a) : r = p ∨ r = q := by
  have l := Nat.le_of_dvd ha.1 rd
  exact H.cover r hr (Nat.le_trans l cut) fun rn =>
    ha.2.2 r hr l (Nat.dvd_sub rn rd)

private theorem small (H : Two n p q) (ha : Survives n a) (cut : a ≤ p*q)
    {k : Nat} (kd : k ∣ a) (hk : 1 < k) : p ≤ k := by
  obtain ⟨r,hr,rd⟩ := prime_factor hk
  have := Nat.le_of_dvd (by omega : 0 < k) rd
  have := H.lt
  rcases supports H ha cut hr (Nat.dvd_trans rd kd) with e | e <;> omega

theorem product_survives (H : Two n p q) : Survives n (p*q) := by
  have hp := H.left.1
  have hq := H.right.1
  refine ⟨Nat.mul_pos (by omega) (by omega),H.bound,?_⟩
  intro r hr le rd
  have avoid : ¬ r ∣ n := by
    intro rn
    have e : n-(n-p*q) = p*q := by have := H.bound; omega
    have d := Nat.dvd_sub rn rd
    rw [e] at d
    have c : Nat.Coprime p n := by
      apply (coprime_iff_no_common_prime (by omega : 0 < p)).mpr
      intro s hs sd
      rcases H.left.2 s sd with h | h
      · have := hs.1; omega
      · exact h.symm ▸ H.mp
    have f : Nat.Coprime q n := by
      apply (coprime_iff_no_common_prime (by omega : 0 < q)).mpr
      intro s hs sd
      rcases H.right.2 s sd with h | h
      · have := hs.1; omega
      · exact h.symm ▸ H.mq
    exact Nat.not_coprime_of_dvd_of_dvd hr.1 d rn (c.mul_left f)
  apply avoid
  have d : r ∣ p*q := by
    rcases H.cover r hr le avoid with e | e
    · rw [e]; exact Nat.dvd_mul_right _ _
    · rw [e]; exact Nat.dvd_mul_left _ _
  have t := Nat.dvd_add rd d
  rw [Nat.sub_add_cancel (Nat.le_of_lt H.bound)] at t
  exact t

/-- Both cross congruences suppress the entire open interval (p,pq). -/
theorem desert (H : Two n p q) (sq : q ≤ p*p)
    (hq : p ∣ n-q) (hs : q ∣ n-p*p)
    (lo : p < a) (hi : a < p*q) : ¬ Survives n a := by
  intro ha
  have hp := H.left.1
  have pq := H.lt
  have cut := Nat.le_of_lt hi
  obtain ⟨r,hr,rd⟩ := prime_factor (by omega : 1 < a)
  have exclude : ¬ q ∣ a := by
    rintro ⟨k,e⟩
    have l : k < p := by
      apply Nat.lt_of_mul_lt_mul_left (a := q)
      rw [← e,Nat.mul_comm q p]
      exact hi
    have d : k ∣ a := e.symm ▸ Nat.dvd_mul_left k q
    by_cases big : 1 < k
    · have := small H ha cut d big; omega
    have u : k = 1 := by
      by_cases z : k = 0
      · rw [z,Nat.mul_zero] at e; omega
      · omega
    rw [u,Nat.mul_one] at e
    subst a
    exact ha.2.2 p H.left (Nat.le_of_lt pq) hq
  have pa : p ∣ a := by
    rcases supports H ha cut hr rd with e | e
    · exact e ▸ rd
    · exact False.elim (exclude (e ▸ rd))
  obtain ⟨k,e⟩ := pa
  have kl : k < q := Nat.lt_of_mul_lt_mul_left (e ▸ hi : p*k < p*q)
  have kg : 1 < k := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [Nat.mul_one,← e]
    exact lo
  obtain ⟨s,hs',sk⟩ := prime_factor kg
  have kd : k ∣ a := e.symm ▸ Nat.dvd_mul_left k p
  have pk : p ∣ k := by
    rcases supports H ha cut hs' (Nat.dvd_trans sk kd) with h | h
    · exact h ▸ sk
    · exact False.elim (exclude (h ▸ Nat.dvd_trans sk kd))
  obtain ⟨j,f⟩ := pk
  have jl : j < p := Nat.lt_of_mul_lt_mul_left (by omega : p*j < p*p)
  have jd : j ∣ k := f.symm ▸ Nat.dvd_mul_left j p
  have ju : j = 1 := by
    by_cases big : 1 < j
    · have := small H ha cut (Nat.dvd_trans jd kd) big; omega
    by_cases z : j = 0
    · rw [z,Nat.mul_zero] at f; omega
    · omega
  rw [ju,Nat.mul_one] at f
  rw [f] at e
  subst a
  exact ha.2.2 q H.right sq hs

end Erdos460.Acquisition.SquareEscape
#print axioms Erdos460.Acquisition.SquareEscape.product_survives
#print axioms Erdos460.Acquisition.SquareEscape.desert

namespace Erdos460.Acquisition.SquareEscape

private theorem inverse (a b : Nat) (ha : 0 < a) (hb : 0 < b) (c : Nat.Coprime a b) :
    ∃ x y, a*x = b*y+1 := by
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · have h : Nat.Coprime a (b-a) := by
      unfold Nat.Coprime
      rw [Nat.gcd_sub_self_right (Nat.le_of_lt lt)]
      exact c
    obtain ⟨x,y,e⟩ := inverse a (b-a) ha (by omega) h
    refine ⟨x+y,y,?_⟩
    rw [Nat.mul_add,e,Nat.sub_mul]
    have := Nat.mul_le_mul_right y (Nat.le_of_lt lt)
    omega
  · subst b
    have := (Nat.coprime_self a).mp c
    exact ⟨1,0,by omega⟩
  · have h : Nat.Coprime (a-b) b := by
      unfold Nat.Coprime
      rw [Nat.gcd_sub_self_left (Nat.le_of_lt gt)]
      exact c
    obtain ⟨x,y,e⟩ := inverse (a-b) b (by omega) hb h
    refine ⟨x,y+x,?_⟩
    rw [Nat.sub_mul] at e
    rw [Nat.mul_add]
    omega
termination_by a+b

private theorem distinct {p q : Nat} (hp : Prime p) (hq : Prime q) (ne : p ≠ q) :
    Nat.Coprime p q := by
  apply (coprime_iff_no_common_prime (by have := hp.1; omega : 0 < p)).mpr
  intro r hr rd rq
  have := hr.1
  rcases hp.2 r rd with h | h <;> rcases hq.2 r rq with f | f <;> omega

private theorem wheel {p q : Nat} (hp : Prime p) (hq : Prime q) (d : Nat) :
    ∃ w, 0 < w ∧ Nat.Coprime w (p*q) ∧
      ∀ r, Prime r → r ≤ d → r ≠ p → r ≠ q → r ∣ w := by
  induction d with
  | zero => exact ⟨1,by decide,Nat.coprime_one_left _,fun r hr _ => by have := hr.1; omega⟩
  | succ d ih =>
    obtain ⟨w,hw,c,h⟩ := ih
    by_cases b : Prime (d+1) ∧ d+1 ≠ p ∧ d+1 ≠ q
    · have t := (distinct b.1 hp b.2.1).mul_right (distinct b.1 hq b.2.2)
      refine ⟨(d+1)*w,Nat.mul_pos (by omega) hw,t.mul_left c,?_⟩
      intro r hr le np nq
      by_cases e : r = d+1
      · rw [e]; exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_trans (h r hr (by omega) np nq) (Nat.dvd_mul_left _ _)
    · refine ⟨w,hw,c,?_⟩
      intro r hr le np nq
      by_cases e : r = d+1
      · subst r; exact False.elim (b ⟨hr,np,nq⟩)
      · exact h r hr (by omega) np nq

/-- Unconditional arithmetic progression construction for any prime pair. -/
theorem realize {p q : Nat} (hp : Prime p) (hq : Prime q) (lt : p < q) (K : Nat) :
    ∃ n, K < n ∧ Two n p q ∧ p ∣ n-q ∧ q ∣ n-p*p := by
  have h := hp.1
  have pq := Nat.mul_pos (by omega : 0 < p) (by omega : 0 < q)
  obtain ⟨w,hw,c,cover⟩ := wheel hp hq (p*q)
  obtain ⟨x,y,e⟩ := inverse w (p*q) hw pq c
  let t := K+p*q+1
  let n := w*x*(q+p*p) + (p*q)*(w*t)
  have wt := Nat.mul_le_mul_right t hw
  rw [Nat.one_mul] at wt
  have prod := Nat.mul_le_mul_right (w*t) pq
  rw [Nat.one_mul] at prod
  have big : K < n ∧ p*q < n := by unfold n; unfold t at *; omega
  have wn : w ∣ n := Nat.dvd_add
    (Nat.dvd_trans (Nat.dvd_mul_right w x) (Nat.dvd_mul_right _ _))
    (Nat.dvd_trans (Nat.dvd_mul_right w t) (Nat.dvd_mul_left _ _))
  let m := p*q*y*(q+p*p) + p*q*(w*t)
  have eq : n = m + (q+p*p) := by
    unfold n m
    rw [e,Nat.add_mul,Nat.one_mul]
    omega
  have md : p*q ∣ m := Nat.dvd_add
    (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    (Nat.dvd_mul_right _ _)
  have pd : p ∣ n-q := by
    rw [show n-q = m+p*p by omega]
    exact Nat.dvd_add (Nat.dvd_trans (Nat.dvd_mul_right _ _) md) (Nat.dvd_mul_right _ _)
  have qd : q ∣ n-p*p := by
    rw [show n-p*p = m+q by omega]
    exact Nat.dvd_add (Nat.dvd_trans (Nat.dvd_mul_left _ _) md) (Nat.dvd_refl _)
  refine ⟨n,big.1,⟨hp,hq,lt,big.2,?_,?_,?_⟩,pd,qd⟩
  · intro pn
    have d := Nat.dvd_sub pn pd
    rw [show n-(n-q) = q by omega] at d
    exact absurd ((distinct hp hq (by omega)).eq_one_of_dvd d) (by omega)
  · intro qn
    have d := Nat.dvd_sub qn qd
    rw [show n-(n-p*p) = p*p by omega] at d
    have f := distinct hq hp (by omega)
    have := (f.mul_right f).eq_one_of_dvd d
    omega
  · intro r hr le nr
    by_cases rp : r = p
    · exact Or.inl rp
    by_cases rq : r = q
    · exact Or.inr rq
    exact False.elim (nr (Nat.dvd_trans (cover r hr le rp rq) wn))

end Erdos460.Acquisition.SquareEscape
#print axioms Erdos460.Acquisition.SquareEscape.realize

namespace Erdos460.Acquisition.SquareEscape

private theorem initial {n p q a : Nat} (H : Two n p q) (lo : 0 < a) (hi : a ≤ p) :
    Survives n a ↔ a = 1 ∨ a = p := by
  have hp := H.left.1
  have pq := H.lt
  have mul := Nat.mul_le_mul_left p (by omega : 1 ≤ q)
  rw [Nat.mul_one] at mul
  have cut := H.bound
  constructor
  · intro ha
    by_cases u : a = 1
    · exact Or.inl u
    obtain ⟨r,hr,rd⟩ := prime_factor (by omega : 1 < a)
    have := Nat.le_of_dvd lo rd
    rcases supports H ha (by omega) hr rd with e | e <;> omega
  · intro eq
    refine ⟨lo,by omega,?_⟩
    intro r hr le rd
    have := hr.1
    have ap : a = p := by omega
    have t : ¬ r ∣ n := by
      intro rn
      have d := Nat.dvd_sub rn rd
      rw [show n-(n-a) = a by omega,ap] at d
      rcases H.left.2 r d with h | h
      · omega
      · exact H.mp (h ▸ rn)
    have e : r = p := by rcases H.cover r hr (by omega) t with h | h <;> omega
    apply t
    have d : r ∣ a := by rw [ap,e]; exact Nat.dvd_refl _
    have z := Nat.dvd_add rd d
    rw [Nat.sub_add_cancel (by omega : a ≤ n)] at z
    exact z

/-- At arbitrarily late common endpoints the third rough offset is exactly
pq, while the anchored greedy scan already selects beyond p by p². -/
theorem separation {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hp3 : 3 ≤ p) (lt : p < q) (sq : q < p*p) (K : Nat) :
    ∃ n, K < n ∧ p*q < n ∧
      (∀ a, 0 < a → a ≤ p*q → (Survives n a ↔ a = 1 ∨ a = p ∨ a = p*q)) ∧
      (∀ S, Greedy n S → ∃ d, p < d ∧ d ≤ p*p ∧ S d) := by
  obtain ⟨n,big,H,pd,qd⟩ := realize hp hq lt K
  have mul := (Nat.mul_lt_mul_left (by omega : 0 < p)).mpr lt
  have cut := H.bound
  refine ⟨n,big,cut,?_,?_⟩
  · intro a lo hi
    by_cases e : a = p*q
    · subst a; exact ⟨fun _ => Or.inr (Or.inr rfl),fun _ => product_survives H⟩
    by_cases le : a ≤ p
    · rw [initial H lo le]
      omega
    have := desert H (Nat.le_of_lt sq) pd qd (by omega : p < a) (by omega : a < p*q)
    exact ⟨fun ha => False.elim (this ha), fun h => by omega⟩
  · intro S G
    apply escape G hp hp3 (by omega) H.mp
    intro r hr low
    apply Classical.byContradiction
    intro nr
    rcases H.cover r hr (by omega) nr with h | h <;> omega

end Erdos460.Acquisition.SquareEscape
#print axioms Erdos460.Acquisition.SquareEscape.separation
