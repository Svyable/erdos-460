import research.PackedChallenge

/-!
One budget over all earlier greedy blockers of an arbitrary compatible packing.
The global height has two parts. Only an odd endpoint losing the first choice
can spend the larger tariff, and that premium uses only divisors of n−1.
All costs are rational. No sieve estimates are assumed.
-/

namespace Erdos460.Packed.Shared
open Erdos460.Acquisition
open Classical

variable {n d a p M : Nat} {S T : Nat → Prop}

/-- Columns (1,0,0) and (1,M,N) coincide over F_p. For a prime p this
is exactly rank one, since both leading entries are units. -/
def dropAt (p M N : Nat) : Prop :=
  (1 % p, 0 % p, 0 % p) = (1 % p, M % p, N % p)

theorem drop_iff : dropAt p M n ↔ p ∣ M ∧ p ∣ n := by
  simp [dropAt, Nat.dvd_iff_mod_eq_zero, eq_comm]

/-- A list may contain just enough actual blockers to hit the inserted rows.
When an odd endpoint loses 1 we also allow the automatic even-mark witness. -/
structure Cut (n : Nat) (S T : Nat → Prop) (B : List Nat) : Prop where
  lost : ∀ b ∈ B, positive S b ∧ ¬T b
  covers : ∀ d, T d → ¬S d → ∃ b ∈ B, Hits n b d
  first : n % 2 = 1 → ¬T 1 → 1 ∈ B

def marks (n : Nat) (B : List Nat) := (B.map (fun b => n-b)).prod

theorem mark_dvd {B : List Nat} (hb : a ∈ B) : n-a ∣ marks n B := by
  induction B with
  | nil => simp at hb
  | cons b B ih =>
    change n-a ∣ (n-b)*marks n B
    rcases List.mem_cons.mp hb with h | h
    · subst b; exact Nat.dvd_mul_right ..
    · exact Nat.dvd_mul_left_of_dvd (ih h) _

theorem marks_height {B : List Nat} (hs : Greedy n S) (hb : Cut n S T B) :
    0 < marks n B ∧ marks n B ≤ n ^ B.length := by
  have h : ∀ b ∈ B, b < n := fun b h => ((hs b).mp (hb.lost b h).1.2).1
  clear hb
  induction B with
  | nil => simp [marks]
  | cons b B ih =>
    have hbn := h b (by simp)
    obtain ⟨hl,hu⟩ := ih (fun c hc => h c (by simp [hc]))
    change 0 < (n-b)*marks n B ∧ (n-b)*marks n B ≤ n ^ (B.length+1)
    rw [Nat.pow_succ, Nat.mul_comm (n^B.length)]
    exact ⟨Nat.mul_pos (by omega) hl,Nat.mul_le_mul (by omega) hu⟩

theorem first_in (hs : Greedy n S) (hn : 1 < n) : S 1 := by
  apply (hs 1).mpr
  refine ⟨hn,?_⟩
  intro a ha _
  rw [show a = 0 by omega,Nat.sub_zero]
  apply (coprime_iff_no_common_prime (by omega)).mpr
  intro q hq h1 h0
  have he := Nat.dvd_sub h0 h1
  rw [show n-(n-1) = 1 by omega,Nat.dvd_one] at he
  have := hq.1
  omega

noncomputable def fullCut (n : Nat) (S T : Nat → Prop) :=
  (List.range n).filter (fun b => decide (positive S b ∧ ¬ T b))

theorem full_cut (hs : Greedy n S) (ht : Packing n T) (hn : 1 < n) :
    Cut n S T (fullCut n S T) := by
  have hmem : ∀ b, b ∈ fullCut n S T ↔ positive S b ∧ ¬T b := by
    intro b
    simp only [fullCut,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨((hs b).mp h.1.2).1,h⟩⟩
  refine ⟨fun b hb => (hmem b).mp hb,?_,fun _ h => (hmem 1).mpr ⟨⟨by decide,first_in hs hn⟩,h⟩⟩
  intro d hd hx
  obtain ⟨b,hb,he,hh⟩ := earlier hs ht hd hx
  exact ⟨b,(hmem b).mpr ⟨hb,he⟩,hh⟩

def Premium (n : Nat) (T : Nat → Prop) (p : Nat) : Prop :=
  n % 2 = 1 ∧ ¬T 1 ∧ p ∣ n-1 ∧ T (1+p)

noncomputable def floorAt (n : Nat) (T : Nat → Prop) (p : Nat) :=
  if Premium n T p then 1+p else 1+2*p

theorem floor_pos : 0 < floorAt n T p := by unfold floorAt; split <;> omega

theorem odd_of_not_first (hs : Greedy n S) (ha : positive S a) (hne : a ≠ 1) :
    ¬ 2 ∣ n-a := by
  have han := ((hs a).mp ha.2).1
  have hap := ha.1
  by_cases h : 2 ∣ n
  · exact fun he => Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) he h
      ((packed hs).valid a ha).2.2
  · have h' : 2 ∣ n-1 := by omega
    exact fun he => Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) he h'
      (greedy_pairwise hs ha.2 (first_in hs (by omega)) hne)

theorem double_step (h1 : ¬2 ∣ n-a) (h2 : ¬2 ∣ n-d)
    (had : a < d) (hd : d < n) (ha : 0 < a)
    (hp : Prime p) (hpa : p ∣ n-a) (hpd : p ∣ n-d) : 1+2*p ≤ d := by
  have hgap := Nat.dvd_sub hpa hpd
  rw [show n-a-(n-d) = d-a by omega] at hgap
  have hpe : ¬2 ∣ p := fun h => h1 (Nat.dvd_trans h hpa)
  obtain ⟨k,hk⟩ := hgap
  have hkp : 2 ≤ k := by
    by_cases hk0 : k=0
    · simp [hk0] at hk; omega
    by_cases hk1 : k=1
    · simp [hk1] at hk; omega
    omega
  have h := Nat.mul_le_mul_left p hkp
  have := hp.1
  omega

/-- Every insertion gives a genuine local rank loss for a common left
factor M. An even inserted mark at an odd endpoint is charged to 2 at 1. -/
theorem witness {B : List Nat} (hs : Greedy n S) (ht : Packing n T)
    (hb : Cut n S T B) (hd : T d) (hx : ¬ S d) :
    ∃ p, Prime p ∧ dropAt p (marks n B) (n-d) ∧ floorAt n T p ≤ d := by
  obtain ⟨a,ha,had,hfail⟩ := hb.covers d hd hx
  obtain ⟨ha',hout⟩ := hb.lost a ha
  obtain ⟨hd0,hdn,hanc⟩ := ht.valid d hd
  have ha0 := ha'.1
  by_cases he : 2 ∣ n-d
  · have hodd : n % 2 = 1 := by
      have ht2 : ¬2 ∣ n := fun h => Nat.not_coprime_of_dvd_of_dvd
        (by decide : 1<2) he h hanc
      omega
    have h2 : 2 ∣ n-1 := by omega
    have hne : d ≠ 1 := fun e => hx (e.symm ▸ first_in hs (by omega))
    have hnt : ¬T 1 := fun h => Nat.not_coprime_of_dvd_of_dvd
      (by decide : 1<2) he h2 (ht.apart d 1 hd h hne)
    have prime2 : Prime 2 := by
      refine ⟨by decide,fun r hr => ?_⟩
      have := Nat.le_of_dvd (by decide : 0<2) hr
      have : r ≠ 0 := by intro h; subst r; simp at hr
      omega
    refine ⟨2,prime2, drop_iff.mpr
      ⟨Nat.dvd_trans h2 (mark_dvd (hb.first hodd hnt)),he⟩,?_⟩
    rw [floorAt]
    split
    · omega
    · next hn =>
        have h3 : d ≠ 1+2 := fun e => hn ⟨hodd,hnt,h2,e ▸ hd⟩
        omega
  have hex : ∃ p, Prime p ∧ p ∣ n-d ∧ p ∣ n-a := by
    apply Classical.byContradiction
    intro h
    exact hfail ((coprime_iff_no_common_prime (by omega)).mpr
      fun p hp hpd hpa => h ⟨p,hp,hpd,hpa⟩)
  obtain ⟨p,hp,hpd,hpa⟩ := hex
  refine ⟨p,hp,drop_iff.mpr ⟨Nat.dvd_trans hpa (mark_dvd ha),hpd⟩,?_⟩
  rw [floorAt]
  split
  · have hg := Nat.dvd_sub hpa hpd
    rw [show n-a-(n-d) = d-a by omega] at hg
    have := Nat.le_of_dvd (by omega : 0 < d-a) hg
    omega
  · rename_i hnp
    by_cases h2 : 2 ∣ n-a
    · have h : a=1 := Classical.byContradiction fun h => odd_of_not_first hs ha' h h2
      subst a
      have hne : d ≠ 1+p := fun e => hnp ⟨by omega,hout,hpa,e ▸ hd⟩
      have hg := Nat.dvd_sub hpa hpd
      rw [show n-1-(n-d) = d-1 by omega] at hg
      obtain ⟨k,hk⟩ := hg
      have hkp : 2 ≤ k := by
        by_cases hk0 : k=0
        · simp [hk0] at hk; omega
        by_cases hk1 : k=1
        · simp [hk1] at hk; omega
        omega
      have := Nat.mul_le_mul_left p hkp
      omega
    exact double_step h2 he had hdn ha0 hp hpa hpd

noncomputable def added (S T : Nat → Prop) (d : Nat) := T d ∧ ¬ S d
noncomputable def lost (S T : Nat → Prop) (d : Nat) := positive S d ∧ ¬T d

noncomputable def crossings (n : Nat) (S T : Nat → Prop) :=
  (List.range n).filter (fun d => decide (added S T d))

/-- The same integer at every prime. Only factors common to the two
sides of the cut can pay. -/
noncomputable def height (n : Nat) (S T : Nat → Prop) (B : List Nat) :=
  Nat.gcd (marks n B) (marks n (crossings n S T))

theorem height_bounds {B : List Nat} (hs : Greedy n S) (hb : Cut n S T B) :
    0 < height n S T B ∧ height n S T B ≤ n ^ B.length := by
  obtain ⟨h,h'⟩ := marks_height hs hb
  exact ⟨Nat.gcd_pos_of_pos_left _ h,
    Nat.le_trans (Nat.le_of_dvd h (Nat.gcd_dvd_left ..)) h'⟩

noncomputable def price (n : Nat) (T : Nat → Prop) (M p : Nat) : Rat :=
  if Prime p ∧ p ∣ M then w (floorAt n T p) else 0

noncomputable def send (n : Nat) (S T : Nat → Prop) (M d p : Nat) : Rat :=
  if added S T d ∧ Prime p ∧ dropAt p M (n-d) ∧ floorAt n T p ≤ d
  then w d else 0

theorem price_nn : 0 ≤ price n T M p := by
  unfold price
  split
  · exact Rat.le_of_lt (wpos floor_pos)
  · exact Rat.le_refl

theorem send_nn (ht : Packing n T) : 0 ≤ send n S T M d p := by
  unfold send
  split
  · next h => exact Rat.le_of_lt (wpos (ht.valid d h.1.1).1)
  · exact Rat.le_refl

theorem column (ht : Packing n T) :
    total n (fun i => send n S T M i p) ≤ price n T M p := by
  by_cases h : ∃ d, added S T d ∧ Prime p ∧ dropAt p M (n-d) ∧ floorAt n T p ≤ d
  · obtain ⟨i,hi⟩ := h
    have hpd := drop_iff.mp hi.2.2.1
    rw [single (ht.valid i hi.1.1).2.1]
    · rw [send,ite_eq_left hi,price,ite_eq_left ⟨hi.2.1,hpd.1⟩]
      exact wmono floor_pos hi.2.2.2
    · intro j _ hne
      unfold send
      split
      · next hj =>
          exact False.elim (Nat.not_coprime_of_dvd_of_dvd hi.2.1.1
            (drop_iff.mp hj.2.2.1).2 hpd.2 (ht.apart j i hj.1.1 hi.1.1 hne))
      · rfl
  · have he : ∀ i, ¬(added S T i ∧ Prime p ∧ dropAt p M (n-i) ∧ floorAt n T p ≤ i) :=
      fun i hi => h ⟨i,hi⟩
    simp only [send,he,ite_false,zeros]
    exact price_nn

theorem row_bound {B : List Nat} (hs : Greedy n S) (ht : Packing n T)
    (hb : Cut n S T B) (i : Nat) :
    bill (added S T) i ≤ total n (send n S T (height n S T B) i) := by
  by_cases hi : added S T i
  · obtain ⟨q,hq,hr,hf⟩ := witness hs ht hb hi.1 hi.2
    obtain ⟨hm,hd⟩ := drop_iff.mp hr
    obtain ⟨hpos,hlt,_⟩ := ht.valid i hi.1
    have hi' : i ∈ crossings n S T := by simp [crossings,hlt,hi]
    have hh : q ∣ height n S T B :=
      Nat.dvd_gcd hm (Nat.dvd_trans hd (mark_dvd hi'))
    have := Nat.le_of_dvd (by omega : 0 < n-i) hd
    have hle := one_le (f := send n S T (height n S T B) i)
      (show q < n by omega) (fun _ _ => send_nn ht)
    rw [send, ite_eq_left ⟨hi,hq,drop_iff.mpr ⟨hh,hd⟩,hf⟩] at hle
    rwa [bill,ite_eq_left hi]
  · rw [bill,ite_eq_right hi]
    exact nonneg fun _ _ => send_nn ht

theorem rank_budget {B : List Nat} (hs : Greedy n S) (ht : Packing n T)
    (hb : Cut n S T B) :
    total n (bill (added S T)) ≤ total n (price n T (height n S T B)) := by
  have h := mono (n:=n) fun i _ => row_bound hs ht hb i
  rw [swap] at h
  exact Rat.le_trans h (mono fun _ _ => column ht)

theorem accounting (ht : Packing n T) :
    total n (bill T) + total n (bill (lost S T)) =
    greedyCost n S + total n (bill (added S T)) := by
  rw [← actual_cost,← add,← add]
  apply eqsum
  intro i _
  by_cases he : T i
  · have hh := (ht.valid i he).1
    by_cases hi : S i <;> simp [bill,added,lost,positive,he,hi,hh,Rat.add_zero,Rat.zero_add]
  · by_cases hi : positive S i <;> simp [bill,added,lost,he,hi,Rat.zero_add,Rat.add_zero]

theorem gain {B : List Nat} (hs : Greedy n S) (ht : Packing n T)
    (hb : Cut n S T B) :
    total n (bill T) + total n (bill (lost S T)) ≤
    greedyCost n S + total n (price n T (height n S T B)) := by
  rw [accounting ht]
  exact Rat.add_le_add_left.mpr (rank_budget hs ht hb)

/-- Count and squarefree product over a half-open interval of labels. -/
noncomputable def count (M z : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => count M z i + if Prime i ∧ i ∣ M ∧ z < i then 1 else 0

noncomputable def radical (M z : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => radical M z i * if Prime i ∧ i ∣ M ∧ z < i then i else 1

theorem higher_coprime {i z q : Nat} (hq : Prime q) (hi : i ≤ q) :
    Nat.Coprime (radical M z i) q := by
  induction i with
  | zero => exact Nat.coprime_one_left q
  | succ i ih =>
    rw [radical]
    apply Nat.Coprime.mul_left (ih (by omega))
    split
    · next h =>
        have hp := h.1.1
        have hg := Nat.gcd_dvd_right i q
        rcases hq.2 _ hg with he | he
        · exact he
        · have := Nat.le_of_dvd (show 0<i by omega) (Nat.gcd_dvd_left i q)
          omega
    · exact Nat.coprime_one_left q

theorem radical_dvd (i z M : Nat) : radical M z i ∣ M := by
  induction i with
  | zero => exact Nat.one_dvd M
  | succ i ih =>
    rw [radical]
    split
    · next h => exact (higher_coprime h.1 (Nat.le_refl i)).mul_dvd_of_dvd_of_dvd ih h.2.1
    · simpa using ih

theorem count_power (i z : Nat) (hm : 0 < M) :
    (z+1) ^ count M z i ≤ M := by
  have h : (z+1) ^ count M z i ≤ radical M z i := by
    induction i with
    | zero => simp [count,radical]
    | succ i ih =>
      rw [count,radical]
      split
      · next he =>
          rw [Nat.pow_succ]
          exact Nat.mul_le_mul ih he.2.2
      · simpa using ih
  exact Nat.le_trans h (Nat.le_of_dvd hm (radical_dvd i z M))

/-- Above the small cutoff y the larger price must come from a factor
of n−1. All other primes above z share the total cut height. -/
noncomputable def band (n : Nat) (T : Nat → Prop) (y z p : Nat) : Rat :=
  if Prime p ∧ p ≤ z then
    if Premium n T p ∧ p ≤ y then w (1+p) else w (1+2*p)
  else 0

noncomputable def tail (M z : Nat) (r : Rat) (p : Nat) : Rat :=
  if Prime p ∧ p ∣ M ∧ z < p then r else 0

theorem tail_eq (M z i : Nat) (r : Rat) :
    total i (tail M z r) = (count M z i : Rat) * r := by
  induction i with
  | zero => simp [total,count]
  | succ i ih =>
    rw [total,ih,count,tail]
    split <;> simp [Rat.natCast_add,Rat.add_mul,Rat.one_mul,Rat.add_zero]

theorem tail_nn {z : Nat} {r : Rat} (h : 0 ≤ r) :
    0 ≤ tail M z r p := by
  unfold tail
  split
  · exact h
  · exact Rat.le_refl

theorem split_price {y z : Nat} (hyz : y ≤ z) :
    price n T M p ≤ band n T y z p + tail (n-1) y (w (1+y)) p +
      tail M z (w (1+2*z)) p := by
  have h1 : 0 ≤ tail (n-1) y (w (1+y)) p := tail_nn (Rat.le_of_lt (wpos (by omega)))
  have h2 : 0 ≤ tail M z (w (1+2*z)) p := tail_nn (Rat.le_of_lt (wpos (by omega)))
  have h3 : 0 ≤ band n T y z p := by
    unfold band
    split
    · split <;> exact Rat.le_of_lt (wpos (by omega))
    · exact Rat.le_refl
  rw [price]
  split
  · next h =>
      rw [floorAt]
      split
      · next he =>
          by_cases hpy : p ≤ y
          · have hb : band n T y z p = w (1+p) := by
              rw [band,ite_eq_left ⟨h.1,Nat.le_trans hpy hyz⟩,ite_eq_left ⟨he,hpy⟩]
            grind
          · have hh : tail (n-1) y (w (1+y)) p = w (1+y) := by
              rw [tail,ite_eq_left ⟨h.1,he.2.2.1,by omega⟩]
            have := wmono (show 0 < 1+y by omega) (show 1+y ≤ 1+p by omega)
            grind
      · by_cases hpz : p ≤ z
        · have hb : w (1+2*p) ≤ band n T y z p := by
            rw [band,ite_eq_left ⟨h.1,hpz⟩]
            split
            · exact wmono (by omega) (by omega)
            · exact Rat.le_refl
          grind
        · have hh : tail M z (w (1+2*z)) p = w (1+2*z) := by
            rw [tail,ite_eq_left ⟨h.1,h.2,by omega⟩]
          have := wmono (show 0 < 1+2*z by omega) (show 1+2*z ≤ 1+2*p by omega)
          grind
  · grind

theorem two_cutoffs {B : List Nat} {y z : Nat} (hs : Greedy n S) (ht : Packing n T)
    (hb : Cut n S T B) (hyz : y ≤ z) :
    total n (bill T) + total n (bill (lost S T)) ≤
    greedyCost n S + (total n (band n T y z) +
      (count (n-1) y n : Rat) * w (1+y) +
      (count (height n S T B) z n : Rat) * w (1+2*z)) := by
  apply Rat.le_trans (gain hs ht hb)
  apply Rat.add_le_add_left.mpr
  rw [← tail_eq,← tail_eq,← add,← add]
  exact mono fun _ _ => split_price hyz

/-- Finite, all-endpoint form, with no assumption on the number of removed
owners. r and s are logarithmic capacity tests, expressed with integers. -/
theorem envelope {B : List Nat} {y z r s : Nat} (hn : 1 < n)
    (hs : Greedy n S) (ht : Packing n T) (hb : Cut n S T B) (hyz : y ≤ z)
    (hr : n-1 < (y+1)^(r+1)) (hs' : n^B.length < (z+1)^(s+1)) :
    total n (bill T) + total n (bill (lost S T)) ≤
    greedyCost n S + (total n (band n T y z) +
      (r : Rat) * w (1+y) + (s : Rat) * w (1+2*z)) := by
  obtain ⟨hp,hu⟩ := height_bounds hs hb
  have ha : count (n-1) y n ≤ r := by
    apply Nat.le_of_not_gt
    intro h
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by omega) h)
      (count_power n y (by omega : 0<n-1))) hr
  have hb' : count (height n S T B) z n ≤ s := by
    apply Nat.le_of_not_gt
    intro h
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by omega) h)
      (Nat.le_trans (count_power n z hp) hu)) hs'
  have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ha)
    (Rat.le_of_lt (wpos (show 0<1+y by omega)))
  have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hb')
    (Rat.le_of_lt (wpos (show 0<1+2*z by omega)))
  have h3 := two_cutoffs hs ht hb hyz
  grind

/-- Directly measure which of the high-paying offsets really occur. -/
noncomputable def reference (z p : Nat) : Rat :=
  if Prime p ∧ p ≤ z then w (1+p) else 0

noncomputable def missing (n : Nat) (T : Nat → Prop) (z p : Nat) : Rat :=
  if Prime p ∧ p ≤ z ∧ ¬ Premium n T p then w (1+p) else 0

theorem premium_inserted (hs : Greedy n S) (ht : Packing n T)
    (hp : Prime p) (he : Premium n T p) : added S T (1+p) := by
  have hd := he.2.2.2
  have hpn := (ht.valid _ hd).2.1
  have hq := hp.1
  have hh : p ∣ n-(1+p) := by
    rw [show n-(1+p)=n-1-p by omega]
    exact Nat.dvd_sub he.2.2.1 (Nat.dvd_refl _)
  exact ⟨hd,fun h => Nat.not_coprime_of_dvd_of_dvd hq hh he.2.2.1
    (greedy_pairwise hs h (first_in hs (by omega)) (by omega))⟩

theorem saving (hp : Prime p) :
    w (1+2*p) + (2/5:Rat)*w (1+p) ≤ w (1+p) := by
  have h := hp.1
  have h1 := Rat.natCast_pos.mpr (show 0<1+p by omega)
  have h2 := Rat.natCast_pos.mpr (show 0<1+2*p by omega)
  have e1 := Rat.div_mul_cancel (a := 1) (Rat.lt_iff_le_and_ne.mp h1).2.symm
  have e2 := Rat.div_mul_cancel (a := 1) (Rat.lt_iff_le_and_ne.mp h2).2.symm
  have ht := Rat.natCast_le_natCast.mpr (show 5*(1+p) ≤ 3*(1+2*p) by omega)
  apply Rat.le_of_mul_le_mul_right _ h1
  have hw : w (1+p) * ((1+p:Nat):Rat) = 1 := e1
  rw [Rat.add_mul, Rat.mul_assoc, hw]
  apply Rat.le_of_mul_le_mul_right _ h2
  rw [Rat.add_mul, Rat.mul_assoc (w (1+2*p)), Rat.mul_comm ((1+p:Nat):Rat), ← Rat.mul_assoc,w,e2]
  simp only [Rat.natCast_mul] at ht
  grind

theorem deficit_row {z : Nat} :
    band n T z z p + (2/5:Rat) * missing n T z p ≤ reference z p := by
  by_cases h : Prime p ∧ p ≤ z
  · by_cases he : Premium n T p
    · simp [band,missing,reference,h.1,h.2,he,Rat.mul_zero,Rat.add_zero]
    · simpa [band,missing,reference,h.1,h.2,he] using saving h.1
  · have hn : ¬(Prime p ∧ p ≤ z ∧ ¬ Premium n T p) := fun he => h ⟨he.1,he.2.1⟩
    simp [band,missing,reference,h,hn,Rat.mul_zero,Rat.add_zero]

theorem factor_total (i : Nat) (f : Nat → Rat) (c : Rat) :
    total i (fun j => c*f j) = c*total i f := by
  induction i with
  | zero => simp [total,Rat.mul_zero]
  | succ i ih => rw [total,ih,total,Rat.mul_add]

theorem deficit {z : Nat} :
    total n (band n T z z) + (2/5:Rat) * total n (missing n T z) ≤
      total n (reference z) := by
  rw [← factor_total,← add]
  exact mono fun _ _ => deficit_row

/-- One integer comparison supplies the error. No upper bound on n−1 or
the number of lost owners is needed if the common divisor is small. -/
theorem stability {B : List Nat} {z s : Nat} (hs : Greedy n S)
    (ht : Packing n T) (hb : Cut n S T B)
    (hsize : height n S T B < (z+1)^(s+1)) :
    total n (bill T) + total n (bill (lost S T)) +
      (2/5:Rat) * total n (missing n T z) ≤
      greedyCost n S + total n (reference z) + (s:Rat)*w (1+z) := by
  let M := height n S T B
  have hcap : count M z n ≤ s := by
    apply Nat.le_of_not_gt
    intro h
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by omega) h)
      (count_power n z (height_bounds hs hb).1)) hsize
  have hr : total n (price n T M) ≤
      total n (band n T z z) + (count M z n : Rat)*w (1+z) := by
    rw [← tail_eq,← add]
    apply mono
    intro i _
    by_cases hi : i ≤ z
    · have hz : ¬(Prime i ∧ i ∣ M ∧ z<i) := fun h => by omega
      rw [tail,ite_eq_right hz,Rat.add_zero,band,price,floorAt]
      by_cases hp : Prime i
      · simp only [hp,hi,true_and,and_true,ite_true]
        split
        · split <;> exact Rat.le_refl
        · split <;> exact Rat.le_of_lt (wpos (by omega))
      · simp [hp]
    · have hz : ¬ (Prime i ∧ i ≤ z) := fun h => hi h.2
      rw [band,ite_eq_right hz,Rat.zero_add,price,tail]
      simp only [show z<i by omega,and_true]
      split
      · apply wmono (by omega)
        unfold floorAt
        split <;> omega
      · exact Rat.le_refl
  have h0 := gain hs ht hb
  change _ ≤ greedyCost n S + total n (price n T M) at h0
  have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hcap)
    (Rat.le_of_lt (wpos (show 0<1+z by omega)))
  have h2 := deficit (n:=n) (T:=T) (z:=z)
  grind

/-- Fraction of the maximal weight 1/(p+1) available at p. -/
noncomputable def share (n : Nat) (T : Nat → Prop) (p : Nat) : Rat :=
  w (floorAt n T p) * ((1+p:Nat):Rat)

theorem share_bounds : 0 ≤ share n T p ∧ share n T p ≤ 1 := by
  have hp := Rat.natCast_pos.mpr (show 0<1+p by omega)
  have hle := wmono (show 0<1+p by omega) (show 1+p ≤ floorAt n T p by
    unfold floorAt; split <;> omega)
  have h1 := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hp)
  have h2 : w (1+p) * ((1+p:Nat):Rat) = 1 :=
    Rat.div_mul_cancel (Rat.lt_iff_le_and_ne.mp hp).2.symm
  rw [h2] at h1
  exact ⟨Rat.mul_nonneg (Rat.le_of_lt (wpos floor_pos)) (Rat.le_of_lt hp),h1⟩

theorem share_price :
    share n T p * w (1+p) = w (floorAt n T p) := by
  have hp := Rat.natCast_pos.mpr (show 0<1+p by omega)
  have h2 : w (1+p) * ((1+p:Nat):Rat) = 1 :=
    Rat.div_mul_cancel (Rat.lt_iff_le_and_ne.mp hp).2.symm
  rw [share,Rat.mul_assoc,Rat.mul_comm ((1+p:Nat):Rat),h2,Rat.mul_one]

noncomputable def credit (n : Nat) (T : Nat → Prop) (M U p : Nat) : Rat :=
  if Prime p ∧ p ≤ U ∧ p ∣ M then share n T p else 0

noncomputable def flat (D p : Nat) : Rat :=
  if Prime p ∧ p ≤ D then w (1+D) else 0

theorem pivot {D U : Nat} :
    price n T M p + flat D p ≤ reference D p +
      credit n T M U p * w (1+D) + tail M U (w (1+U)) p := by
  have hgap : flat D p ≤ reference D p := by
    rw [flat,reference]
    split
    · next h => exact wmono (by omega) (by omega)
    · exact Rat.le_refl
  have hnn := tail_nn (M:=M) (z:=U) (p:=p)
    (Rat.le_of_lt (wpos (show 0<1+U by omega)))
  by_cases h : Prime p ∧ p ∣ M
  · rw [price,ite_eq_left h]
    by_cases hpu : p ≤ U
    · rw [credit,ite_eq_left ⟨h.1,hpu,h.2⟩]
      have hp := share_price (n:=n) (T:=T) (p:=p)
      by_cases hpd : p ≤ D
      · rw [reference,ite_eq_left ⟨h.1,hpd⟩,flat,ite_eq_left ⟨h.1,hpd⟩]
        have hle := wmono (show 0<1+p by omega) (show 1+p ≤ 1+D by omega)
        have hn : 0 ≤ 1 - share n T p := by
          have := (share_bounds (n:=n) (T:=T) (p:=p)).2
          grind
        have hm := Rat.mul_le_mul_of_nonneg_left hle hn
        simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,Rat.one_mul] at hm
        grind
      · have hn : ¬ (Prime p ∧ p ≤ D) := fun e => hpd e.2
        rw [reference,ite_eq_right hn,flat,ite_eq_right hn]
        have hle := wmono (show 0<1+D by omega) (show 1+D ≤ 1+p by omega)
        have hm := Rat.mul_le_mul_of_nonneg_left hle (share_bounds (n:=n) (T:=T) (p:=p)).1
        grind
    · have hn : ¬ (Prime p ∧ p ≤ U ∧ p ∣ M) := fun e => hpu e.2.1
      rw [credit,ite_eq_right hn,tail,ite_eq_left ⟨h.1,h.2,by omega⟩,Rat.zero_mul]
      have hle := wmono (show 0<1+U by omega) (show 1+U ≤ floorAt n T p by
        unfold floorAt; split <;> omega)
      grind
  · have hn : ¬ (Prime p ∧ p ≤ U ∧ p ∣ M) := fun e => h ⟨e.1,e.2.2⟩
    rw [price,ite_eq_right h,credit,ite_eq_right hn,Rat.zero_mul]
    grind

/-- The many-primes implication at the same endpoint. The left flat sum
is pi(D)/(D+1) for D<n. Every local discount is carried into the count. -/
theorem prime_pressure {B : List Nat} {D U : Nat} (hs : Greedy n S)
    (ht : Packing n T) (hb : Cut n S T B) :
    total n (bill (added S T)) + total n (flat D) ≤ total n (reference D) +
      total n (credit n T (height n S T B) U) * w (1+D) +
      (count (height n S T B) U n : Rat) * w (1+U) := by
  have h := rank_budget hs ht hb
  apply Rat.le_trans (Rat.add_le_add_right.mpr h)
  rw [Rat.mul_comm (total n (credit n T (height n S T B) U)), ← factor_total, ← tail_eq, ← add, ← add, ← add]
  exact mono fun p _ => by
    rw [Rat.mul_comm (w (1+D))]
    exact pivot

def early (T : Nat → Prop) (U d : Nat) := T d ∧ d ≤ U
def small (B : List Nat) (U : Nat) := B.filter (fun a => decide (a ≤ U))

theorem early_pack {U : Nat} (ht : Packing n T) : Packing n (early T U) :=
  ⟨fun d hd => ht.valid d hd.1,fun a b ha hb => ht.apart a b ha.1 hb.1⟩

theorem small_cut {B : List Nat} {U : Nat} (hu : 1 ≤ U) (hb : Cut n S T B) :
    Cut n S (early T U) (small B U) := by
  have hm : ∀ b, b ∈ small B U ↔ b ∈ B ∧ b ≤ U := by
    intro b
    simp [small]
  constructor
  · intro b he
    have h := hb.lost b ((hm b).mp he).1
    exact ⟨h.1,fun hx => h.2 hx.1⟩
  · intro i hi hn
    obtain ⟨a,ha,hh⟩ := hb.covers i hi.1 hn
    exact ⟨a,(hm a).mpr ⟨ha,Nat.le_trans (Nat.le_of_lt hh.1) hi.2⟩,hh⟩
  · intro ho h
    exact (hm 1).mpr ⟨hb.first ho (fun ht => h ⟨ht,hu⟩),hu⟩

noncomputable def lateSend (n : Nat) (S T : Nat → Prop) (M U d p : Nat) :=
  if added S T d ∧ U < d ∧ Prime p ∧ dropAt p M (n-d) then w d else 0

theorem late_column {U : Nat} (ht : Packing n T) :
    total n (fun d => lateSend n S T M U d p) ≤ tail M 0 (w (1+U)) p := by
  by_cases h : ∃ i, added S T i ∧ U < i ∧ Prime p ∧ dropAt p M (n-i)
  · obtain ⟨i,hi,hl,hp,hr⟩ := h
    obtain ⟨hm,hd⟩ := drop_iff.mp hr
    have := hp.1
    rw [single (ht.valid i hi.1).2.1]
    · rw [lateSend,ite_eq_left ⟨hi,hl,hp,hr⟩,tail,ite_eq_left ⟨hp,hm,by omega⟩]
      exact wmono (by omega) (by omega)
    · intro j _ hne
      unfold lateSend
      split
      · next hj =>
          exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1
            (drop_iff.mp hj.2.2.2).2 hd (ht.apart j i hj.1.1 hi.1 hne))
      · rfl
  · have he : ∀ i, ¬(added S T i ∧ U < i ∧ Prime p ∧ dropAt p M (n-i)) :=
      fun i hi => h ⟨i,hi⟩
    simp only [lateSend,he,ite_false,zeros]
    exact tail_nn (Rat.le_of_lt (wpos (by omega)))

theorem early_bound {B : List Nat} {U : Nat} (hs : Greedy n S)
    (ht : Packing n T) (hb : Cut n S T B) :
    total n (bill (added S T)) ≤ total n (bill (added S (early T U))) +
      (count (marks n B) 0 n : Rat) * w (1+U) := by
  let f := lateSend n S T (marks n B) U
  have hnn : ∀ i j, 0 ≤ f i j := by
    intro i j
    unfold f lateSend
    split
    · next h => exact Rat.le_of_lt (wpos (ht.valid i h.1.1).1)
    · exact Rat.le_refl
  have h : ∀ i, bill (added S T) i ≤ bill (added S (early T U)) i + total n (f i) := by
    intro i
    have hn := nonneg (n:=n) (f:= f i) fun j _ => hnn i j
    by_cases hi : added S T i
    · rw [bill,ite_eq_left hi]
      by_cases hu : i ≤ U
      · rw [bill,ite_eq_left (show added S (early T U) i from ⟨⟨hi.1,hu⟩,hi.2⟩)]
        grind
      · obtain ⟨q,hq,hr,_⟩ := witness hs ht hb hi.1 hi.2
        obtain ⟨hpos,hlt,_⟩ := ht.valid i hi.1
        have := Nat.le_of_dvd (by omega : 0 < n-i) (drop_iff.mp hr).2
        have hl := one_le (f := f i) (show q < n by omega) (fun _ _ => hnn i _)
        have he : f i q = w i := by
          rw [show f i q = lateSend n S T (marks n B) U i q by rfl,
            lateSend,ite_eq_left ⟨hi,by omega,hq,hr⟩]
        rw [he] at hl
        rw [bill,ite_eq_right (show ¬ added S (early T U) i from fun h => hu h.1.2),Rat.zero_add]
        exact hl
    · have he : ¬ added S (early T U) i := fun e => hi ⟨e.1.1,e.2⟩
      rw [bill,ite_eq_right hi,bill,ite_eq_right he,Rat.zero_add]
      exact hn
  have hr := mono (n:=n) fun i _ => h i
  rw [add,swap] at hr
  rw [← tail_eq]
  exact Rat.le_trans hr (Rat.add_le_add_left.mpr (mono fun _ _ => late_column ht))

/-- Only blockers ≤ U appear in the weighted prime count. All larger
offsets and larger labels are paid for by the two explicit remainders. -/
theorem inverse_bound {B : List Nat} {D U : Nat} (hu : 1 ≤ U) (hs : Greedy n S)
    (ht : Packing n T) (hb : Cut n S T B) :
    let H := height n S (early T U) (small B U)
    total n (bill T) + total n (bill (lost S T)) + total n (flat D) ≤
      greedyCost n S + total n (reference D) +
      total n (credit n (early T U) H U) * w (1+D) +
      (count H U n : Rat) * w (1+U) + (count (marks n B) 0 n : Rat) * w (1+U) := by
  dsimp only
  rw [accounting ht]
  have h1 := early_bound (U:=U) hs ht hb
  have h2 := prime_pressure (U:=U) (D:=D) hs (early_pack ht) (small_cut hu hb)
  grind


/-- Smooth products of the missing primes control the genuine early scan. -/
def Free (n m : Nat) : Prop := 0 < m ∧ Nat.Coprime m (n-1)

theorem shifted_free (hs : Greedy n S) {m : Nat} (hm : 0 < m) (h : S (1+m)) :
    Free n m := by
  have hlt := ((hs _).mp h).1
  have hc := greedy_pairwise hs h (first_in hs (by omega)) (by omega)
  rw [Nat.coprime_iff_gcd_eq_one] at hc
  refine ⟨hm,?_⟩
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm]
  have hsum : n-1 = (n-(1+m))+m := by omega
  rw [hsum,Nat.gcd_add_self_left]
  rw [hsum,Nat.add_comm (n-(1+m)) m,Nat.gcd_add_self_right] at hc
  exact hc

theorem two_selected (hs : Greedy n S) (hn : 2 < n) (hodd : n%2=1) : S 2 := by
  apply (hs 2).mpr
  refine ⟨hn,fun b h _ => ?_⟩
  apply (coprime_iff_no_common_prime (by omega)).mpr
  intro q hq hq2 hqb
  have hg := Nat.dvd_sub hqb hq2
  rw [show n-b-(n-2)=2-b by omega] at hg
  have hle := Nat.le_of_dvd (by omega : 0<2-b) hg
  have := hq.1
  have he : q=2 := by omega
  subst q
  omega

theorem wprod (a b : Nat) : w (a*b) = w a * w b := by
  simp only [w,Rat.div_def,Rat.mul_one,Rat.natCast_mul,Rat.inv_mul_rev,Rat.mul_comm]

noncomputable def cell (n : Nat) (T : Nat → Prop) (z m p k : Nat) :=
  if m=p*k then (3/2:Rat) * missing n T z p * bill (Free n) k else 0

theorem free_nn (n i : Nat) : 0 ≤ bill (Free n) i := by
  unfold bill
  split
  · next h => exact Rat.le_of_lt (wpos h.1)
  · exact Rat.le_refl

theorem missing_nn {z : Nat} : 0 ≤ missing n T z p := by
  unfold missing
  split
  · exact Rat.le_of_lt (wpos (by omega))
  · exact Rat.le_refl

theorem cell_nn {z m k : Nat} : 0 ≤ cell n T z m p k := by
  unfold cell
  split
  · exact Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) missing_nn) (free_nn ..)
  · exact Rat.le_refl

theorem missing_tariff (hp : Prime p) :
    w p ≤ (3/2:Rat)*w (1+p) := by
  have := hp.1
  have h1 := Rat.natCast_pos.mpr (show 0<p by omega)
  have h2 := Rat.natCast_pos.mpr (show 0<1+p by omega)
  have e1 : w p * (p:Rat) = 1 := Rat.div_mul_cancel (Rat.lt_iff_le_and_ne.mp h1).2.symm
  have e2 : w (1+p) * ((1+p:Nat):Rat) = 1 := Rat.div_mul_cancel (Rat.lt_iff_le_and_ne.mp h2).2.symm
  have hh := Rat.natCast_le_natCast.mpr (show 2*(1+p) ≤ 3*p by omega)
  apply Rat.le_of_mul_le_mul_right _ h2
  rw [Rat.mul_assoc (3/2:Rat),e2]
  apply Rat.le_of_mul_le_mul_right _ h1
  rw [Rat.mul_assoc (w p), Rat.mul_comm ((1+p:Nat):Rat),←Rat.mul_assoc,e1]
  simp only [Rat.natCast_mul] at hh
  grind

theorem free_row {m z : Nat} (hmz : m ≤ z) :
    bill (Free n) m ≤ (if m=1 then (1:Rat) else 0) +
      total (z+1) (fun q => total (z+1) (cell n T z m q)) := by
  have hn : 0 ≤ total (z+1) (fun q => total (z+1) (cell n T z m q)) :=
    nonneg fun _ _ => nonneg fun _ _ => cell_nn
  by_cases he : m=1
  · subst m
    rw [ite_eq_left rfl,bill]
    have hw : w 1 = 1 := by decide +kernel
    split <;> grind
  rw [ite_eq_right he,Rat.zero_add,bill]
  split
  · next hf =>
      have h0 := hf.1
      obtain ⟨q,hq,k,hk⟩ := prime_factor (by omega : 1<m)
      have hq1 := hq.1
      have hqle := Nat.le_of_dvd h0 (show q ∣ m from ⟨k,hk⟩)
      have hkle := Nat.le_of_dvd h0 (show k ∣ m from ⟨q,by rw [hk,Nat.mul_comm]⟩)
      have hc := hf.2
      rw [hk] at hc
      have hfree : Free n k := by
        refine ⟨?_,hc.coprime_mul_left⟩
        by_cases h : k=0
        · simp [h] at hk; omega
        omega
      have hnq : ¬ Premium n T q := fun hh =>
        Nat.not_coprime_of_dvd_of_dvd hq1 (Nat.dvd_mul_right ..) hh.2.2.1 hc
      have hl := one_le (f:=cell n T z m q) (show k<z+1 by omega) (fun _ _ => cell_nn)
      have hu := one_le (f:=fun a => total (z+1) (cell n T z m a))
        (show q<z+1 by omega) (fun _ _ => nonneg fun _ _ => cell_nn)
      apply Rat.le_trans _ (Rat.le_trans hl hu)
      rw [cell,ite_eq_left hk,bill,ite_eq_left hfree,missing,
          ite_eq_left ⟨hq,by omega,hnq⟩,hk,wprod]
      exact Rat.mul_le_mul_of_nonneg_right (missing_tariff hq) (Rat.le_of_lt (wpos hfree.1))
  · exact hn

theorem cell_column {z k : Nat} :
    total (z+1) (fun m => cell n T z m p k) ≤
      (3/2:Rat)*missing n T z p*bill (Free n) k := by
  by_cases h : p*k < z+1
  · rw [single h]
    · simp [cell]
    · intro j _ hj
      simp [cell,hj]
  · have he : ∀ i, i < z+1 → cell n T z i p k = 0 := by
      intro i hi
      rw [cell,ite_eq_right (by omega)]
    rw [eqsum he,zeros]
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) missing_nn) (free_nn ..)

/-- A multiplication-table estimate that uses no Euler product. -/
theorem free_bound {z : Nat} (hz : 1 ≤ z) :
    total (z+1) (bill (Free n)) ≤ 1 +
      (3/2:Rat) * total (z+1) (missing n T z) * total (z+1) (bill (Free n)) := by
  have hr := mono (n:=z+1) (f:=bill (Free n))
    (fun m hm => free_row (z:=z) (m:=m) (T:=T) (by omega))
  let f : Nat → Rat := fun m => if m=1 then 1 else 0
  have ho : total (z+1) f = 1 := by
    rw [single (show 1<z+1 by omega)]
    · simp [f]
    · intro j _ hj
      simp [f,hj]
  rw [add,ho,swap] at hr
  apply Rat.le_trans hr
  apply Rat.add_le_add_left.mpr
  rw [←factor_total (z+1) (missing n T z) (3/2),Rat.mul_comm (total _ _),←factor_total]
  apply mono
  intro q _
  rw [swap,Rat.mul_comm (total _ _),←factor_total]
  exact mono fun _ _ => cell_column

noncomputable def extra (S : Nat → Prop) (m : Nat) : Rat :=
  open Classical in
  if 1<m ∧ S (1+m) then w (1+m) else 0

theorem extra_bound {z : Nat} (hz : 1 ≤ z) (hs : Greedy n S) :
    total (z+1) (extra S) + 1 ≤ total (z+1) (bill (Free n)) := by
  let g : Nat → Rat := fun m => if m=1 then 1 else 0
  have ho : total (z+1) g = 1 := by
    rw [single (show 1<z+1 by omega)]
    · simp [g]
    · intro j _ hj
      simp [g,hj]
  rw [←ho,←add]
  apply mono
  intro m _
  by_cases he : m=1
  · subst m
    have hf : Free n 1 := ⟨by decide,Nat.coprime_one_left _⟩
    have hw : w 1 = 1 := by decide +kernel
    simp [extra,g,bill,hf,hw,Rat.zero_add]
  rw [show g m = 0 by simp [g,he], Rat.add_zero, extra]
  split
  · next hh =>
      rw [bill,ite_eq_left (shifted_free hs (by omega) hh.2)]
      exact wmono (by omega) (by omega)
  · exact free_nn ..

theorem early_rigidity {z : Nat} (hz : 1 ≤ z) (hs : Greedy n S)
    (hsmall : total (z+1) (missing n T z) ≤ (1/3:Rat)) :
    total (z+1) (extra S) ≤ 3 * total (z+1) (missing n T z) := by
  let R := total (z+1) (bill (Free n))
  let E := total (z+1) (missing n T z)
  have hf : R ≤ 1 + (3/2:Rat)*E*R := free_bound hz
  have hu : 0 ≤ R := nonneg fun _ _ => free_nn ..
  have hp : 0 ≤ E := nonneg fun _ _ => missing_nn
  change E ≤ (1/3:Rat) at hsmall
  have hm := Rat.mul_le_mul_of_nonneg_right hsmall hu
  have hr : R ≤ 2 := by grind
  have ht := Rat.mul_le_mul_of_nonneg_left hr hp
  have ha : total (z+1) (extra S) + 1 ≤ R := extra_bound hz hs
  change _ ≤ 3*E
  grind

/-- A high gain and a heavy true greedy prefix compete at the same n. -/
theorem gain_vs_prefix {B : List Nat} {z s : Nat} (hz : 1 ≤ z) (hzn : z < n)
    (hs : Greedy n S) (ht : Packing n T) (hb : Cut n S T B)
    (hsize : height n S T B < (z+1)^(s+1)) :
    total n (bill T) + total n (bill (lost S T)) +
      (2/15:Rat) * min 1 (total (z+1) (extra S)) ≤
      greedyCost n S + total n (reference z) + (s:Rat)*w (1+z) := by
  have he := extend (f:=missing n T z) hzn (fun _ => missing_nn)
  have hg := stability hs ht hb hsize
  have hm : min 1 (total (z+1) (extra S)) ≤ 3 * total (z+1) (missing n T z) := by
    by_cases hc : total (z+1) (missing n T z) ≤ (1/3:Rat)
    · have := early_rigidity hz hs hc
      grind
    · grind
  grind

set_option pp.fullNames true
#print axioms drop_iff
#print axioms mark_dvd
#print axioms marks_height
#print axioms first_in
#print axioms full_cut
#print axioms floor_pos
#print axioms odd_of_not_first
#print axioms double_step
#print axioms witness
#print axioms height_bounds
#print axioms price_nn
#print axioms send_nn
#print axioms column
#print axioms row_bound
#print axioms rank_budget
#print axioms accounting
#print axioms gain
#print axioms higher_coprime
#print axioms radical_dvd
#print axioms count_power
#print axioms tail_eq
#print axioms tail_nn
#print axioms split_price
#print axioms two_cutoffs
#print axioms envelope
#print axioms premium_inserted
#print axioms saving
#print axioms deficit_row
#print axioms factor_total
#print axioms deficit
#print axioms stability
#print axioms share_bounds
#print axioms share_price
#print axioms pivot
#print axioms prime_pressure
#print axioms early_pack
#print axioms small_cut
#print axioms late_column
#print axioms early_bound
#print axioms inverse_bound
#print axioms shifted_free
#print axioms two_selected
#print axioms wprod
#print axioms free_nn
#print axioms missing_nn
#print axioms cell_nn
#print axioms missing_tariff
#print axioms free_row
#print axioms cell_column
#print axioms free_bound
#print axioms extra_bound
#print axioms early_rigidity
#print axioms gain_vs_prefix

end Erdos460.Packed.Shared
