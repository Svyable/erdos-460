import research.Amplification

/-! Charging inherited selections at a shifted endpoint to their parent blockers. -/
namespace Erdos460.Packed.Cascade
open Erdos460.Acquisition Amplify
open Classical

variable {n h b d p z K : Nat}

def Link (n h b d p : Nat) : Prop :=
  Prime p ∧ p ∣ n-b ∧ p ∣ n+h-d

def Edge (n h b d : Nat) : Prop :=
  selected n b ∧ h+b < d ∧ selected (n+h) d ∧ Short (n+h) d ∧
    ∃ p, Link n h b d p

def Large (n h b z d : Nat) : Prop :=
  Edge n h b d ∧ ∃ p, z < p ∧ Link n h b d p

noncomputable def load (n h b : Nat) := total (n+h) (bill (Edge n h b))

def Heavy (n h K b : Nat) : Prop := (K:Rat)*w (h+b) < load n h b

theorem lost (e : Edge n h b d) : ¬ selected (n+h) (h+b) := by
  obtain ⟨_,lt,hd,_,p,hp,hb,hm⟩ := e
  intro s
  exact Nat.not_coprime_of_dvd_of_dvd hp.1 hm
    (show p ∣ n+h-(h+b) by rwa [show n+h-(h+b)=n-b by omega])
    (((selected_greedy _ d).mp hd).2 _ lt s)

theorem collision {m i : Nat} (hi : i < m) (s : ¬ selected m i) :
    ∃ a, a < i ∧ selected m a ∧ ∃ q, Prime q ∧ q ∣ m-a ∧ q ∣ m-i := by
  apply Classical.byContradiction
  intro bad
  apply s
  apply (selected_greedy m i).mpr
  refine ⟨hi,fun a ha sa => ?_⟩
  exact (coprime_iff_no_common_prime (by omega)).mpr
    fun q hq qi qa => bad ⟨a,ha,sa,q,hq,qa,qi⟩

theorem incoming (e : Edge n h b d) :
    ∃ c, c < h+b ∧ selected (n+h) c ∧ ∃ q, Link n h b c q ∧
      ∀ j, Edge n h b j → ¬ q ∣ n+h-j := by
  have := ((selected_greedy _ _).mp e.2.2.1).1
  have := e.2.1
  obtain ⟨c,hc,sc,q,hq,qc,qb⟩ := collision (by omega) (lost e)
  rw [show n+h-(h+b)=n-b by omega] at qb
  refine ⟨c,hc,sc,q,⟨hq,qb,qc⟩,fun j ej qj => ?_⟩
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 qj qc
    (((selected_greedy _ _).mp ej.2.2.1).2 c (Nat.lt_trans hc ej.2.1) sc)

noncomputable def charge (n h b z d p : Nat) : Rat :=
  if Edge n h b d ∧ z < p ∧ Link n h b d p then w d else 0

theorem charge_nn (n h b z d p : Nat) : 0 ≤ charge n h b z d p := by
  unfold charge
  split
  · next e => exact Rat.le_of_lt (wpos (Nat.zero_lt_of_lt e.1.2.1))
  · exact Rat.le_refl

theorem large_bound (hh : 0 < h) (n b z : Nat) :
    total (n+h) (bill (Large n h b z)) ≤
      (Shared.count (n-b) z (n+h) : Rat) * w (h+b) := by
  have row : total (n+h) (bill (Large n h b z)) ≤
      total (n+h) (fun d => total (n+h) (charge n h b z d)) := by
    apply mono
    intro d hd
    rw [bill]
    split
    · next he =>
      obtain ⟨e,p,hz,l⟩ := he
      have := Nat.le_of_dvd (by omega : 0 < n+h-d) l.2.2
      have := e.2.1
      have r := one_le (n:=n+h) (f:=charge n h b z d) (show p<n+h by omega)
        (fun _ _ => charge_nn ..)
      rwa [charge,ite_eq_left (And.intro e (And.intro hz l))] at r
    · exact nonneg fun _ _ => charge_nn ..
  rw [swap] at row
  rw [← Shared.tail_eq]
  apply Rat.le_trans row
  apply mono
  intro p _
  by_cases ex : ∃ d, Edge n h b d ∧ z < p ∧ Link n h b d p
  · obtain ⟨d,e,hz,l⟩ := ex
    rw [single (((selected_greedy _ _).mp e.2.2.1).1)]
    · rw [charge,ite_eq_left ⟨e,hz,l⟩,Shared.tail,ite_eq_left ⟨l.1,l.2.1,hz⟩]
      exact wmono (by omega) (Nat.le_of_lt e.2.1)
    · intro j _ jne
      rw [charge]
      split
      · next hj => exact False.elim (Nat.not_coprime_of_dvd_of_dvd l.1.1 hj.2.2.2.2 l.2.2
          (greedy_pairwise (selected_greedy _) hj.1.2.2.1 e.2.2.1 jne))
      · rfl
  · rw [eqsum (g:=fun _ => 0) (fun j _ => by
      rw [charge,ite_eq_right (fun a => ex ⟨j,a⟩)]),zeros]
    exact Shared.tail_nn (Rat.le_of_lt (wpos (by omega)))

/-- An unchanged mark and its outgoing edges are mutually exclusive. -/
def Pay (n h K z b d : Nat) : Prop :=
  selected n b ∧ ((d = h+b ∧ selected (n+h) d) ∨
    (Edge n h b d ∧ (¬ Heavy n h K b ∨ Large n h b z d)))

def Core (n h K z d : Nat) : Prop :=
  h < d ∧ selected (n+h) d ∧ Short (n+h) d ∧ ¬ selected n (d-h) ∧
    ∀ b, Edge n h b d → Heavy n h K b ∧ ¬ Large n h b z d

theorem pay_nn (hh : 0 < h) (n K z b d : Nat) : 0 ≤ bill (Pay n h K z b) d := by
  unfold bill
  split
  · next hp =>
    rcases hp.2 with h1|h2
    · exact Rat.le_of_lt (wpos (by have := h1.1; omega))
    · exact Rat.le_of_lt (wpos (Nat.zero_lt_of_lt h2.1.2.1))
  · exact Rat.le_refl

theorem quota (hh : 0 < h) (hk : 1 ≤ K) (hs : n < (z+1)^(K+1)) (b : Nat) :
    total (n+h) (bill (Pay n h K z b)) ≤
      (K:Rat)*(if selected n b then w (h+b) else 0) := by
  by_cases sb : selected n b
  · rw [ite_eq_left sb]
    have bn := ((selected_greedy n b).mp sb).1
    have nn := Rat.le_of_lt (wpos (show 0<h+b by omega))
    by_cases keep : selected (n+h) (h+b)
    · rw [single (show h+b<n+h by omega)]
      · rw [bill,ite_eq_left (show Pay n h K z b (h+b) from ⟨sb,.inl ⟨rfl,keep⟩⟩)]
        have r := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk) nn
        rwa [show ((1:Nat):Rat)=1 by rfl,Rat.one_mul] at r
      · intro j _ ne
        exact ite_eq_right (fun a => a.2.elim (fun x => ne x.1) (fun x => lost x.1 keep))
    · by_cases heavy : Heavy n h K b
      · have cnt : Shared.count (n-b) z (n+h) ≤ K := by
          apply Nat.le_of_not_gt
          intro gt
          have := Nat.le_trans (Nat.pow_le_pow_right (show 0<z+1 by omega) gt)
            (Shared.count_power (n+h) z (by omega : 0<n-b))
          change (z+1)^(K+1) ≤ n-b at this
          omega
        have eq : Pay n h K z b = Large n h b z := by
          funext d
          apply propext
          constructor
          · intro a
            rcases a.2 with ⟨rfl,s⟩|⟨_,t⟩
            · exact False.elim (keep s)
            · exact t.resolve_left (fun no => no heavy)
          · exact fun a => ⟨sb,.inr ⟨a.1,.inr a⟩⟩
        rw [eq]
        exact Rat.le_trans (large_bound hh n b z)
          (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cnt) nn)
      · have eq : Pay n h K z b = Edge n h b := by
          funext d
          apply propext
          constructor
          · intro a
            rcases a.2 with ⟨rfl,s⟩|⟨e,_⟩
            · exact False.elim (keep s)
            · exact e
          · exact fun a => ⟨sb,.inr ⟨a,.inl heavy⟩⟩
        rw [eq]
        exact Rat.not_lt.mp heavy
  · rw [ite_eq_right sb,Rat.mul_zero,eqsum (g:=fun _ => 0) (fun j _ => by simp [bill,Pay,sb]),zeros]
    exact Rat.le_refl

theorem budget {u : Nat} (hn0 : 0<n) (hn : 0 < u) (hh : 0 < h) (hk : 1 ≤ K) (hs : n < (z+1)^(K+1)) :
    total u (fun b => total (n+h) (bill (Pay n h K z b))) ≤
      (K:Rat)*(w h + greedyCost u (selected n)) := by
  have r := mono (n:=u) (fun b _ => quota hh hk hs b)
  rw [Late.scale_total] at r
  apply Rat.le_trans r
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt (Rat.natCast_pos.mpr hk))
  have a : total u (fun b => if b=0 then w h else 0) = w h := by
    rw [single hn (fun j _ ne => by simp [ne]),ite_eq_left rfl]
  rw [← actual_cost,← a,← add]
  apply mono
  intro b _
  by_cases e : b=0
  · subst b
    simp [bill,positive,greedy_zero (selected_greedy n) hn0,Rat.add_zero]
  · have pos : 0<b := by omega
    simp only [bill,positive,pos,true_and,ite_eq_right e,Rat.zero_add]
    split
    · exact wmono pos (by omega)
    · exact Rat.le_refl

theorem covered (hd : h<d) (s : selected (n+h) d) (sh : Short (n+h) d)
    (no : ¬ Core n h K z d) : ∃ b, b<n ∧ Pay n h K z b d := by
  have dn := ((selected_greedy _ _).mp s).1
  by_cases prev : selected n (d-h)
  · exact ⟨d-h,by omega,prev,.inl ⟨by omega,s⟩⟩
  apply Classical.byContradiction
  intro bad
  apply no
  refine ⟨hd,s,sh,prev,fun b e => ?_⟩
  have bn := ((selected_greedy _ _).mp e.1).1
  have neg : ¬ (¬ Heavy n h K b ∨ Large n h b z d) :=
    fun a => bad ⟨b,bn,e.1,.inr ⟨e,a⟩⟩
  exact ⟨Classical.byContradiction (fun a => neg (.inl a)),fun a => neg (.inr a)⟩

noncomputable def residue (n h K z : Nat) := total (n+h) (bill (Core n h K z))
noncomputable def fresh (n h : Nat) := greedyCost (h+1) (selected (n+h))

theorem split_child (hn : 0<n) (h : Nat) :
    cost (n+h) = fresh n h + window (h+1) (n+h) (selected (n+h)) := by
  unfold cost fresh
  generalize selected (n+h) = T
  rw [← whole,← whole]
  unfold window
  rw [show n+h = (h+1)+(n-1) by omega,cut,cut (h+1) (n-1)]
  rw [eqsum (n:=h+1) (f:=bill fun d => 0 < d ∧ h+1 ≤ d ∧ T d)
    (g:=fun _ => 0) (fun d hd => by simp [bill,show ¬ h+1 ≤ d by omega]),zeros,Rat.zero_add]
  apply congrArg (fun x : Rat => total (h+1) (bill fun d => 0<d ∧ 1≤d ∧ T d) + x)
  apply eqsum
  intro d _
  simp [bill,show 1 ≤ h+1+d by omega,show h+1 ≤ h+1+d by omega]

theorem core_nn (n h K z d : Nat) : 0 ≤ bill (Core n h K z) d := by
  rw [bill]
  split
  · next e => exact Rat.le_of_lt (wpos (Nat.zero_lt_of_lt e.1))
  · exact Rat.le_refl

/-- A local version. Only parent offsets strictly below u can pay. -/
theorem local_bound {u A v : Nat} (hn : 0<n) (hu : 0<u) (ha : h<A)
    (hv : v≤n+h) (hv' : v≤h+u) (hh : 0<h) (hk : 1≤K) (hs : n < (z+1)^(K+1)) :
    window A v (selected (n+h)) ≤ window A v (Core n h K z) +
      (K:Rat)*(w h + greedyCost u (selected n)) + 1 := by
  let T := fun d => 0<d ∧ A≤d ∧ selected (n+h) d ∧ d<v
  let R := fun d => 0<d ∧ A≤d ∧ Core n h K z d ∧ d<v
  have eq (P : Nat → Prop) : window A v P =
      total (n+h) (bill fun d => 0<d ∧ A≤d ∧ P d ∧ d<v) := by
    generalize n+h = m at *
    rw [show m=v+(m-v) by omega,cut]
    rw [eqsum (n:=m-v) (g:=fun _ => 0) (fun i _ => by simp [bill,show ¬v+i<v by omega]),
      zeros,Rat.add_zero]
    exact eqsum fun i hi => by simp [bill,hi]
  rw [eq,eq]
  have pk := packed (selected_greedy (n+h))
  have pt : Packing (n+h) T :=
    ⟨fun d a => pk.valid d ⟨a.1,a.2.2.1⟩,
      fun i j a b => pk.apart i j ⟨a.1,a.2.2.1⟩ ⟨b.1,b.2.2.1⟩⟩
  have tax := truncate pt
  have bd := budget hn hu hh hk hs
  rw [swap] at bd
  have bound : total (n+h) (points (n+h) T) ≤ total (n+h) (bill R) +
      total (n+h) (fun d => total u (fun b => bill (Pay n h K z b) d)) := by
    rw [← add]
    apply mono
    intro d _
    have nn := nonneg (n:=u) (f:=fun b => bill (Pay n h K z b) d)
      fun _ _ => pay_nn hh ..
    have nc : 0 ≤ bill R d := bill_nn _ _
    rw [points]
    split
    · next a =>
      by_cases c : Core n h K z d
      · rw [bill,ite_eq_left (show R d from ⟨a.1.1,a.1.2.1,c,a.1.2.2.2⟩)]
        grind
      · obtain ⟨b,_,pay⟩ := covered (Nat.lt_of_lt_of_le ha a.1.2.1) a.1.2.2.1 a.2 c
        have bu : b<u := by
          have := a.1.2.2.2
          rcases pay.2 with x|x
          · have := x.1; omega
          · have := x.1.2.1; omega
        have r := one_le (f:=fun b => bill (Pay n h K z b) d) bu
          fun _ _ => pay_nn hh ..
        rw [bill,ite_eq_left pay] at r
        exact Rat.le_trans r (by grind)
    · exact Rat.add_nonneg nc nn
  change total (n+h) (bill T) ≤ total (n+h) (bill R) + _ + 1
  grind

/-- The overhead is independent of the offset, the height and the cutoff. -/
theorem sandwich (hn : 0<n) (hh : 0<h) (hk : 1≤K) (hs : n < (z+1)^(K+1)) :
    fresh n h + residue n h K z ≤ cost (n+h) ∧
    cost (n+h) ≤ fresh n h + residue n h K z + (K:Rat)*(w h + cost n) + 1 := by
  let T := fun d => 0<d ∧ h+1≤d ∧ selected (n+h) d
  have pk := packed (selected_greedy (n+h))
  have pt : Packing (n+h) T :=
    ⟨fun d a => pk.valid d ⟨a.1,a.2.2⟩,
      fun i j a b => pk.apart i j ⟨a.1,a.2.2⟩ ⟨b.1,b.2.2⟩⟩
  rw [split_child hn]
  change fresh n h + residue n h K z ≤ fresh n h + total (n+h) (bill T) ∧
    fresh n h + total (n+h) (bill T) ≤ _
  constructor
  · apply Rat.add_le_add_left.mpr
    apply mono
    intro d _
    rw [bill]
    split
    · next e =>
      rw [bill,ite_eq_left (show T d from ⟨Nat.zero_lt_of_lt e.1,e.1,e.2.1⟩)]
      exact Rat.le_refl
    · exact bill_nn _ _
  · have r := local_bound hn hn (show h<h+1 by omega) (Nat.le_refl _) (by omega) hh hk hs
    have he : window (h+1) (n+h) (Core n h K z) = residue n h K z := by
      apply eqsum
      intro i _
      have eq : (0<i ∧ h+1≤i ∧ Core n h K z i) ↔ Core n h K z i :=
        ⟨fun a => a.2.2, fun a => ⟨Nat.zero_lt_of_lt a.1,a.1,a⟩⟩
      simp only [bill,eq]
    rw [he] at r
    change total (n+h) (bill T) ≤ residue n h K z + (K:Rat)*(w h + cost n) + 1 at r
    grind

theorem witness (c : Core n h K z d) : ∃ b, Edge n h b d := by
  have dn := ((selected_greedy _ _).mp c.2.1).1
  have dh := c.1
  obtain ⟨b,lt,sb,p,hp,pb,pd⟩ := collision (by omega) c.2.2.2.1
  rw [show n-(d-h)=n+h-d by omega] at pd
  exact ⟨b,sb,by omega,c.2.1,c.2.2.1,p,hp,pb,pd⟩

theorem localized (c : Core n h K z d) :
    ∃ p, Prime p ∧ p ≤ z ∧ d < scale p.log2 := by
  obtain ⟨b,e⟩ := witness c
  obtain ⟨p,l⟩ := e.2.2.2.2
  exact ⟨p,l.1,Nat.le_of_not_gt (fun gt => (c.2.2.2.2 b e).2 ⟨e,p,gt,l⟩),
    c.2.2.1 p l.1 l.2.2⟩

theorem cutoff (c : Core n h K z d) : d < scale z.log2 := by
  obtain ⟨p,hp,le,lt⟩ := localized c
  have := hp.1
  have hlog : p.log2 ≤ z.log2 := by
    apply Nat.le_of_not_gt
    intro gt
    have := (Nat.log2_lt (n:=z) (by omega) (k:=p.log2)).mp gt
    have := Nat.log2_self_le (n:=p) (by omega)
    omega
  exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hlog) hlog) (by omega))

/-- Testing the child through a short prefix suffices. The scan is never restarted. -/
theorem prefix_test {r : Nat} (hn : 0<n) (hh : 0<h) (hk : 1≤K)
    (hs : n < (z+1)^(K+1)) (hr : h<r) (hz : scale z.log2 ≤ r) :
    cost (n+h) ≤ greedyCost r (selected (n+h)) + (K:Rat)*(w h + cost n) + 1 := by
  have a := (sandwich hn hh hk hs).2
  have u : residue n h K z ≤ window (h+1) r (selected (n+h)) := by
    apply Rat.le_trans (extend (f:=bill (Core n h K z)) (Nat.le_max_left (n+h) r)
      (core_nn n h K z))
    rw [show max (n+h) r = r+(max (n+h) r-r) by omega,cut]
    rw [eqsum (n:=max (n+h) r-r) (g:=fun _ => 0) (fun i _ => by
      rw [bill,ite_eq_right (fun c => by have := cutoff c; omega)]),zeros,Rat.add_zero]
    apply mono
    intro i _
    rw [bill]
    split
    · next c =>
      rw [bill,ite_eq_left ⟨Nat.zero_lt_of_lt c.1,c.1,c.2.1⟩]
      exact Rat.le_refl
    · exact bill_nn _ _
  have v := separate (a:=1) (b:=h+1) (c:=h+1) (d:=r)
    (P:=selected (n+h)) (Q:=selected (n+h)) (R:=selected (n+h))
    (by omega) hr (fun _ _ _ _ t => t) (fun _ _ _ _ t => t)
  rw [whole,whole (n:=r)] at v
  unfold fresh at a
  grind

theorem quiet_cost {Y : Nat} (q : ∀ i, 2<i → i≤Y → ¬ selected n i) :
    greedyCost (Y+1) (selected n) ≤ 2 := by
  rw [← actual_cost]
  let f (a i : Nat) : Rat := if i=a then 1 else 0
  have bound (a : Nat) : total (Y+1) (f a) ≤ 1 := by
    by_cases ha : a<Y+1
    · rw [single ha (fun j _ ne => by simp [f,ne])]
      simp [f]
    · rw [eqsum (g:=fun _ => 0) (fun j hj => by simp [f,show j≠a by omega]),zeros]
      decide +kernel
  apply Rat.le_trans (b:=total (Y+1) (fun i => f 1 i + f 2 i))
  · apply mono
    intro i hi
    rw [bill]
    split
    · next s =>
      have := s.1
      have hle := wmono (show 0<1 by decide) s.1
      rw [show w 1=1 by decide +kernel] at hle
      have := Nat.le_of_not_gt (fun gt => q i gt (by omega) s.2)
      unfold f
      grind
    · unfold f; grind
  · rw [add]
    have := bound 1
    have := bound 2
    grind

/-- A quiet parent prefix can coexist with arbitrarily expensive cores,
simultaneously for every prescribed positive shift and every admissible cutoff. -/
theorem obstruction (H A C : Nat) (hk : 1≤K) :
    ∃ Y L, A≤Y ∧ 0<L ∧ ∀ t, L≤t → ∃ n, t<n ∧ n≤t+L+1 ∧ Y<n ∧
      (∀ i, 2<i → i≤Y → ¬ selected n i) ∧ greedyCost (Y+1) (selected n) ≤ 2 ∧
      ∀ h, 0<h → h≤H → ∀ z, n < (z+1)^(K+1) →
        (C:Rat) ≤ window (H+A+1) (Y+1) (Core n h K z) := by
  obtain ⟨Y,L,hl,f⟩ := nearby (H+1) (H+A+1) (C+3*K+1)
  obtain ⟨_,_,_,a⟩ := f L (Nat.le_refl _)
  have := a.band
  refine ⟨Y,L,by omega,hl,fun t ht => ?_⟩
  obtain ⟨M,mt,ml,g⟩ := f t ht
  have := g.large
  have q := fun i hi he => (g.quiet i hi he).2
  have pc := quiet_cost q
  refine ⟨M+1,by omega,by omega,by omega,q,pc,fun h hh hH z hs => ?_⟩
  have l := (g.right (h+1) (by omega) (by omega)).1
  rw [show M+(h+1)=M+1+h by omega] at l
  have lo := Rat.le_trans l (window_mono (u:=H+A+1) (v:=Y+1)
    (Q:=selected (M+1+h)) (Nat.le_refl _) (fun _ _ ha _ s => ⟨ha,s.1⟩))
  have u := local_bound (n:=M+1) (u:=Y+1) (A:=H+A+1) (v:=Y+1)
    (by omega) (by omega) (by omega) (by omega) (by omega) hh hk hs
  have wh := wmono (show 0<1 by decide) hh
  rw [show w 1=1 by decide +kernel] at wh
  have pay := Rat.mul_le_mul_of_nonneg_left
    (show w h + greedyCost (Y+1) (selected (M+1)) ≤ 3 by grind)
    (show 0≤(K:Rat) from Rat.natCast_nonneg)
  simp only [Rat.natCast_add,Rat.natCast_mul,show ((3:Nat):Rat)=3 from rfl,
    show ((1:Nat):Rat)=1 from rfl] at lo
  grind

/-- One common prefix length for a whole block of children. -/
theorem prefix_counts {H r : Nat} (hn : 0<n) (hb : 0<b) (hk : 1≤K)
    (hs : n < (z+1)^(K+1)) (hr : b+H≤r) (hz : scale z.log2 ≤ r) (u : Rat) :
    countBelow H (fun j => greedyCost r (selected (n+(b+j)))) u ≤
      countBelow H (fun j => cost (n+(b+j))) (u+(K:Rat)*(w b + cost n)+1) ∧
    countBelow H (fun j => cost (n+(b+j))) u ≤
      countBelow H (fun j => greedyCost r (selected (n+(b+j)))) u := by
  constructor
  · apply count_mono
    intro j hj cheap
    have a := prefix_test (h:=b+j) hn (by omega) hk hs (by omega) hz
    have ww : w (b+j) + cost n ≤ w b + cost n := Rat.add_le_add_right.mpr (wmono hb (by omega))
    have l := Rat.mul_le_mul_of_nonneg_left
      ww
      (show 0≤(K:Rat) from Rat.natCast_nonneg)
    grind
  · apply count_mono
    intro j _ cheap
    apply Rat.le_trans _ cheap
    unfold cost
    rw [← actual_cost,← actual_cost]
    generalize n+(b+j) = m
    by_cases le : r≤m
    · exact extend le (bill_nn _)
    · rw [show r=m+(r-m) by omega,cut,eqsum (n:=r-m) (g:=fun _ => 0) (fun i _ => by
        have no : ¬ selected m (m+i) := fun a => by
          have := ((selected_greedy _ _).mp a).1
          omega
        simp [bill,positive,no]),zeros,Rat.add_zero]
      exact Rat.le_refl

end Erdos460.Packed.Cascade
#print axioms Erdos460.Packed.Cascade.lost
#print axioms Erdos460.Packed.Cascade.collision
#print axioms Erdos460.Packed.Cascade.incoming
#print axioms Erdos460.Packed.Cascade.charge_nn
#print axioms Erdos460.Packed.Cascade.large_bound
#print axioms Erdos460.Packed.Cascade.pay_nn
#print axioms Erdos460.Packed.Cascade.quota
#print axioms Erdos460.Packed.Cascade.budget
#print axioms Erdos460.Packed.Cascade.covered
#print axioms Erdos460.Packed.Cascade.split_child
#print axioms Erdos460.Packed.Cascade.core_nn
#print axioms Erdos460.Packed.Cascade.local_bound
#print axioms Erdos460.Packed.Cascade.sandwich
#print axioms Erdos460.Packed.Cascade.witness
#print axioms Erdos460.Packed.Cascade.localized
#print axioms Erdos460.Packed.Cascade.cutoff
#print axioms Erdos460.Packed.Cascade.prefix_test
#print axioms Erdos460.Packed.Cascade.quiet_cost
#print axioms Erdos460.Packed.Cascade.obstruction
#print axioms Erdos460.Packed.Cascade.prefix_counts
