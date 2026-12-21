module
public import ShiftDefect
public import Saturation

@[expose] public section
namespace Erdos460.CenterPair
open Finset ProblemSpec ShiftDefect

private theorem gap {Q Y m b : ℕ} (hy : 2 ≤ Y) (fr : Saturation.Frozen Q Y)
    (hm : m.Coprime Q) (hb : b.Coprime Q) (lt : m < b) (short : b-m ≤ 2*Y) :
    m.Coprime b := by
  by_contra bad
  obtain ⟨r,hr,rm,rb⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have large : Y < r := by
    by_contra! h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,rm,fr r hr h⟩) hm
  have two := fr 2 Nat.prime_two hy
  have oddm : ¬ 2 ∣ m := fun d =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,d,two⟩) hm
  have oddb : ¬ 2 ∣ b := fun d =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,d,two⟩) hb
  have oddr : ¬ 2 ∣ r := fun d => oddm (dvd_trans d rm)
  have div := Nat.dvd_sub rb rm
  have := Nat.le_of_dvd (show 0 < b-m by omega) div
  have := Nat.le_of_dvd (show 0 < b-m-r by omega) (Nat.dvd_sub div (dvd_refl r))
  omega

private theorem center {Q n : ℕ} {A : Finset ℕ} (g : Greedy true n A)
    (lo : Q ≤ n) (hi : n ≤ Q+1) (pos : 0 < Q) :
    n = Q ∨ Q ∈ A := by
  by_cases h : n = Q
  · exact .inl h
  right
  apply g.2.2 Q (mem_Ico.mpr ⟨pos,by omega⟩)
  · intro _
    rw [show n = Q+1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right Q)
  · intro b hb _
    have := (mem_Ico.mp (g.1.1 hb)).2
    omega

private theorem avoid {Q n m : ℕ} {A : Finset ℕ} (g : Greedy true n A)
    (lo : Q ≤ n) (hi : n ≤ Q+1) (hm : m ∈ A) (lt : m < Q) :
    m.Coprime Q := by
  rcases center g lo hi (by omega) with rfl | h
  · exact g.2.1 _ hm rfl
  · exact g.1.2 hm h (ne_of_lt lt)

/-- The only extra earlier translates to check through 3Y are the two
neighbors of the center. Above the first 2Y this test still suffices. -/
theorem force {Q Y n m : ℕ} {A : Finset ℕ} (g : Greedy true n A)
    (lo : Q ≤ n) (hi : n ≤ Q+1) (hy : 2 ≤ Y) (fr : Saturation.Frozen Q Y)
    (pos : 0 < m) (lt : m < Q) (cut : Q-m ≤ 3*Y)
    (hc : m.Coprime Q) (left : m ≠ Q-1 → m.Coprime (Q-1))
    (right : n ≠ Q → m.Coprime (Q+1)) : m ∈ A := by
  apply g.2.2 m (mem_Ico.mpr ⟨pos,by omega⟩)
  · intro _
    by_cases e : n = Q
    · exact e.symm ▸ hc
    simpa only [show n = Q+1 by omega] using right e
  intro b hb mb
  have bn := (mem_Ico.mp (g.1.1 hb)).2
  by_cases eq : b = Q
  · exact eq.symm ▸ hc
  by_cases e : b = Q-1
  · subst b
    exact left (by omega)
  have cop := avoid g lo hi hb (by omega)
  have far : Y < Q-b := by
    by_contra! small
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (show Q-b ≠ 1 by omega)
    have rq := fr r hr ((Nat.le_of_dvd (show 0 < Q-b by omega) hd).trans small)
    have rb := Nat.dvd_sub rq hd
    rw [Nat.sub_sub_self (by omega : b ≤ Q)] at rb
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,rb,rq⟩) cop
  exact gap hy fr hc cop mb (by omega)

/-- The same translated integer is selected at both endpoints. -/
theorem common {Q Y n m : ℕ} {A : Finset ℕ} (g : Greedy true n A)
    (lo : Q ≤ n) (hi : n ≤ Q+1) (hy : 2 ≤ Y) (fr : Saturation.Frozen Q Y)
    (pos : 0 < m) (lt : m < Q) (cut : Q-m ≤ 2*Y)
    (hc : m.Coprime Q) : m ∈ A := by
  refine force g lo hi hy fr pos lt (by omega) hc ?_ ?_
  · intro ne
    apply gap hy fr hc _ (by omega) (by omega)
    have : Q = Q-1+1 := by omega
    have h : (Q-1).Coprime (Q-1+1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rwa [← this] at h
  · intro _
    have cp : (Q+1).Coprime Q :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right Q)).symm
    have two := fr 2 Nat.prime_two hy
    have om : ¬ 2 ∣ m := fun d =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,d,two⟩) hc
    exact gap hy fr hc cp (by omega) (by omega)

/-- Both anchored scans have exactly the same eligible prefix through
2Y, apart from the new translate Q at the second endpoint. -/
theorem primorial_prefix {Y n d : ℕ} {A : Finset ℕ} (hy : 2 ≤ Y)
    (lo : primorial Y ≤ n) (hi : n ≤ primorial Y + 1)
    (g : Greedy true n A) (hd : 1 ≤ d) (hu : d ≤ 2*Y) (ht : d < primorial Y) :
    primorial Y - d ∈ A ↔ d = 1 ∨ (d.Prime ∧ Y < d) := by
  have fr : Saturation.Frozen (primorial Y) Y :=
    fun _ hp h => (Nat.Prime.dvd_primorial_iff hp).mpr h
  constructor
  · intro h
    have cop := avoid g lo hi h (by omega)
    by_cases e : d = 1
    · exact .inl e
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd e
    have big : Y < p := by
      by_contra! he
      have pq := fr p hp he
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p,hp,Nat.dvd_sub pq hpd,pq⟩) cop
    have le := Nat.le_of_dvd hd hpd
    have eq : d = p := by
      by_contra ne
      have := Nat.le_of_dvd (show 0 < d-p by omega) (Nat.dvd_sub hpd (dvd_refl p))
      omega
    exact .inr (eq.symm ▸ And.intro hp big)
  · intro e
    apply common g lo hi hy fr (by omega) (by omega) (by omega)
    by_contra h
    obtain ⟨p,hp,hdv,hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have pd := Nat.dvd_sub hpQ hdv
    rw [Nat.sub_sub_self ht.le] at pd
    rcases e with rfl | ⟨pr,gt⟩
    · exact hp.not_dvd_one pd
    have := (Nat.prime_dvd_prime_iff_eq hp pr).mp pd
    have := (Nat.Prime.dvd_primorial_iff hp).mp hpQ
    omega

def front (Y : ℕ) := insert 1 ((Ioc Y (2*Y)).filter Nat.Prime)

theorem primorial_mass {Y n : ℕ} {A : Finset ℕ} (hy : 2 ≤ Y)
    (hsize : 2*Y < primorial Y)
    (lo : primorial Y ≤ n) (hi : n ≤ primorial Y + 1) (g : Greedy true n A) :
    (∑ d ∈ front Y, (1:ℝ) / ((d + (n-primorial Y) : ℕ) : ℝ)) +
      (if n = primorial Y then 0 else 1) ≤ weight n A := by
  classical
  let Q := primorial Y
  have spec : ∀ d ∈ front Y, 1 ≤ d ∧ d < Q ∧ Q-d ∈ A := by
    intro d hd
    rcases mem_insert.mp hd with rfl | hm
    · exact ⟨le_rfl,by unfold Q; omega,
        (primorial_prefix hy lo hi g le_rfl (by omega) (by omega)).2 (.inl rfl)⟩
    obtain ⟨hi',pr⟩ := mem_filter.mp hm
    obtain ⟨gt,le⟩ := mem_Ioc.mp hi'
    exact ⟨pr.one_le,le.trans_lt hsize,
      (primorial_prefix hy lo hi g pr.one_le le (le.trans_lt hsize)).2 (.inr ⟨pr,gt⟩)⟩
  let B := (front Y).image fun d => Q-d
  have sub : B ⊆ A := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    exact (spec d hd).2.2
  have inj : Set.InjOn (fun d => Q-d) (front Y : Set ℕ) := by
    intro d hd e he eq
    have := (spec d hd).2.1
    have := (spec e he).2.1
    change Q-d = Q-e at eq
    omega
  have eqw : (∑ d ∈ front Y, (1:ℝ) / ((d + (n-primorial Y) : ℕ) : ℝ)) = weight n B := by
    unfold weight B
    rw [sum_image inj]
    apply sum_congr rfl
    intro d hd
    have := (spec d hd).2.1
    change Q ≤ n at lo
    rw [show n-(Q-d) = d+(n-primorial Y) by change n-(Q-d) = d+(n-Q); omega]
  rw [eqw]
  split
  · rw [add_zero]
    exact sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
  · rename_i ne
    have hQ : Q ∈ A := (center g lo hi (by omega)).resolve_left ne
    have ex : Q ∉ B := by
      intro h
      obtain ⟨d,hd,e⟩ := mem_image.mp h
      obtain ⟨ha,hb,_⟩ := spec d hd
      omega
    refine le_trans (b := weight n (insert Q B)) ?_
      (sum_le_sum_of_subset_of_nonneg (insert_subset hQ sub) (by intros; positivity))
    unfold weight
    rw [sum_insert ex, show n-Q = 1 by unfold Q; omega]
    simp [add_comm]

/-- A whole block of high rough and proper weights in any prescribed
residue class of starting points. Two common witness sets work for every
scan throughout the block. The starts contain an arithmetic progression. -/
theorem joint_blocks (d r W : ℕ) (hd : 0 < d) (C : ℝ) :
    ∃ P H u : ℕ, 0 < P ∧ ∀ X > H, P ∣ X →
      ∃ Q : ℕ, Q ≡ r [MOD d] ∧ Q+u = X ∧
      ∃ R T : Finset ℕ, ∀ n ∈ Icc Q (Q+W), ∀ A, Greedy true n A →
        R ⊆ roughSet n ∧ T ⊆ A \ roughSet n ∧
        C < weight n R ∧ C < weight n T ∧ 2*C < weight n A := by
  classical
  let s := r+2*d
  have hs : 2 ≤ s := by unfold s; omega
  obtain ⟨a,ha⟩ := window (s+W) C 0 le_rfl
  let D := a+d
  have dd : d ≤ D := by unfold D; omega
  let L := D.factorial
  have dl : d ∣ L := Nat.dvd_factorial hd dd
  let t := (s+W+1)*L
  have ht : s+W < t := Nat.le_mul_of_pos_right _ (Nat.factorial_pos D)
  obtain ⟨b,hb⟩ := window t C 0 le_rfl
  let E := b+D
  have de : D ≤ E := by unfold E; omega
  refine ⟨E.factorial,t+E,t-s,Nat.factorial_pos _,?_⟩
  intro X hX hdiv
  let M := X-t
  let Q := M+s
  have hm : D < M := by unfold M; omega
  have mx : X = M+t := by unfold M; omega
  have lm : L ∣ M := Nat.dvd_sub (dvd_trans (Nat.factorial_dvd_factorial de) hdiv)
    (dvd_mul_left L (s+W+1))
  have zero (Z k : ℕ) (hz : k.factorial ∣ Z) :
      mass (holes Z k) * mass (Icc 1 k) ≤ 0 := by
    have h : holes Z k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hi,pr,nd⟩ := mem_filter.mp hq
      exact nd (dvd_trans (Nat.dvd_factorial pr.pos (mem_Icc.mp hi).2) hz)
    simp [h,mass]
  obtain ⟨T,_,left⟩ := ha D (by unfold D; omega) M hm (zero M D lm)
  obtain ⟨R,_,right⟩ := hb E (by unfold E; omega) X (by omega) (zero X E hdiv)
  have q : Q = M+s := rfl
  refine ⟨Q,?_,by omega,R,T,?_⟩
  · apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by unfold Q s; omega : r ≤ Q)).mpr
    rw [show Q-r = M+2*d by unfold Q s; omega]
    exact dvd_add (dvd_trans dl lm) (dvd_mul_left _ _)
  intro n hn A g
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  obtain ⟨hT,wt,_,pt⟩ := left n (by omega) (by omega) (by omega) (by omega) A g
  obtain ⟨_,wr,_,pr⟩ := right n (by omega) (by omega) (by omega) (by omega) A g
  have subR : R ⊆ roughSet n := fun m h => (pr m h).2 (by omega)
  have subT : T ⊆ A \ roughSet n := fun m h =>
    mem_sdiff.mpr ⟨hT h,fun hr => (show ¬ n < M by omega) ((pt m h).1 hr)⟩
  refine ⟨subR,subT,wr,wt,?_⟩
  have h1 : weight n R ≤ forcedWeight n :=
    sum_le_sum_of_subset_of_nonneg subR (by intros; positivity)
  have h2 : weight n T ≤ properWeight n A :=
    sum_le_sum_of_subset_of_nonneg subT (by intros; positivity)
  rw [full_split g]
  linarith

/-- Through 3Y, adding the new anchor only deletes terms. Beyond this
range the release of earlier blockers must also be taken into account. -/
theorem paired_iff {Q Y m : ℕ} {A B : Finset ℕ}
    (g : Greedy true Q A) (g' : Greedy true (Q+1) B)
    (hy : 2 ≤ Y) (fr : Saturation.Frozen Q Y)
    (pos : 0 < m) (lt : m < Q) (cut : Q-m ≤ 3*Y) :
    (m ∈ A ↔ m.Coprime Q ∧ (m ≠ Q-1 → m.Coprime (Q-1))) ∧
    (m ∈ B ↔ m ∈ A ∧ m.Coprime (Q+1)) := by
  have cp : (Q-1).Coprime Q := by
    have h : (Q-1).Coprime (Q-1+1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ Q)] at h
  have a := common (m := Q-1) g le_rfl (by omega) hy fr (by omega) (by omega) (by omega) cp
  have b := common (m := Q-1) g' (by omega) le_rfl hy fr (by omega) (by omega) (by omega) cp
  have iffA : m ∈ A ↔ m.Coprime Q ∧ (m ≠ Q-1 → m.Coprime (Q-1)) :=
    ⟨fun h => ⟨g.2.1 _ h rfl,fun ne => g.1.2 h a ne⟩,
      fun h => force g le_rfl (by omega) hy fr pos lt cut h.1 h.2 (fun e => (e rfl).elim)⟩
  refine ⟨iffA,?_,?_⟩
  · intro h
    exact ⟨iffA.mpr ⟨avoid g' (by omega) le_rfl h lt,fun ne => g'.1.2 h b ne⟩,g'.2.1 _ h rfl⟩
  · rintro ⟨h,hc⟩
    exact force g' (by omega) le_rfl hy fr pos lt cut
      (iffA.mp h).1 (iffA.mp h).2 (fun _ => hc)

/-- Primorial multiples with simultaneous regeneration at both exceptional
endpoints. The multiplier is unrestricted, not necessarily one. -/
theorem repeated_centers (Y K : ℕ) (C : ℝ) :
    ∃ Q > K, primorial Y ∣ Q ∧ ∃ R T : Finset ℕ,
      ∀ n ∈ Icc Q (Q+1), ∀ A, Greedy true n A →
        R ⊆ roughSet n ∧ T ⊆ A \ roughSet n ∧
        C < weight n R ∧ C < weight n T ∧ 2*C < weight n A := by
  obtain ⟨P,H,u,hp,run⟩ := joint_blocks (primorial Y) 0 1 (primorial_pos Y) C
  let X := P*(K+H+u+1)
  have big : K+H+u+1 ≤ X := Nat.le_mul_of_pos_left _ hp
  obtain ⟨Q,hq,eq,rest⟩ := run X (by omega) (dvd_mul_right _ _)
  exact ⟨Q,by omega,Nat.modEq_zero_iff_dvd.mp hq,rest⟩


/-- If a translate is directly deleted, its age at the new endpoint is
at least R. The hypothesis can be improved by testing the actual anchor. -/
def Delay (Q R : ℕ) (A : Finset ℕ) : Prop :=
  ∀ m ∈ A, ¬ m.Coprime (Q+1) → R ≤ Q+1-m

theorem basic_delay {Q Y : ℕ} {A : Finset ℕ} (g : Greedy true Q A)
    (hy : 2 ≤ Y) (fr : Saturation.Frozen Q Y) : Delay Q (2*(Y+1)) A := by
  intro m hm bad
  have h := (mem_Ico.mp (g.1.1 hm)).2
  have cop := g.2.1 m hm rfl
  have cp : (Q+1).Coprime Q :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right Q)).symm
  have high : 2*Y < Q+1-m := by
    by_contra! low
    exact bad (gap hy fr cop cp (by omega) low)
  have two := fr 2 Nat.prime_two hy
  have odd : ¬ 2 ∣ m := selected_avoids_prime_of_dvd_n g hm Nat.prime_two two
  omega

private theorem apart {Q Y m b : ℕ} (hy : 2 ≤ Y) (fr : Saturation.Frozen Q Y)
    (hm : m.Coprime Q) (hb : b.Coprime Q) (lt : m < b) (bad : ¬ m.Coprime b) :
    2*(Y+1) ≤ b-m := by
  have high : 2*Y < b-m := by
    by_contra! low
    exact bad (gap hy fr hm hb lt low)
  have two := fr 2 Nat.prime_two hy
  have oddm : ¬ 2 ∣ m := fun d =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,d,two⟩) hm
  have oddb : ¬ 2 ∣ b := fun d =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,d,two⟩) hb
  omega

private theorem earlier {n m : ℕ} {A : Finset ℕ} (g : Greedy true n A)
    (pos : 0 < m) (lt : m < n) (hc : m.Coprime n) (miss : m ∉ A) :
    ∃ b ∈ A, m < b ∧ ¬ m.Coprime b := by
  by_contra! h
  exact miss (g.2.2 _ (mem_Ico.mpr ⟨pos,lt⟩) (fun _ => hc) h)

/-- A new selection requires an earlier lost selection. -/
theorem release_delay {Q Y R m : ℕ} {A B : Finset ℕ}
    (g : Greedy true Q A) (g' : Greedy true (Q+1) B)
    (hy : 2 ≤ Y) (fr : Saturation.Frozen Q Y) (wait : Delay Q R A)
    (hm : m ∈ B) (lt : m < Q) (miss : m ∉ A) : R + 2*(Y+1) ≤ Q+1-m := by
  have cm := avoid (Q := Q) g' (by omega) le_rfl hm lt
  obtain ⟨b,hb,mb,bad⟩ := earlier g (mem_Ico.mp (g'.1.1 hm)).1 lt cm miss
  have dist := apart hy fr cm (g.2.1 _ hb rfl) mb bad
  have bl := (mem_Ico.mp (g.1.1 hb)).2
  have bn : b ∉ B := fun h => bad (g'.1.2 hm h (by omega))
  by_cases cp : b.Coprime (Q+1)
  · obtain ⟨c,hc,bc,conf⟩ := earlier g' (mem_Ico.mp (g.1.1 hb)).1 (by omega) cp bn
    have cl := (mem_Ico.mp (g'.1.1 hc)).2
    have cn : c ≠ Q := by
      intro e
      subst c
      exact conf (g.2.1 _ hb rfl)
    have ca : c ∉ A := fun h => conf (g.1.2 hb h (by omega))
    have recBound := release_delay g g' hy fr wait hc (by omega) ca
    omega
  · have := wait b hb cp
    omega
termination_by Q-m
decreasing_by omega

/-- Two alternating changes must occur before an indirect loss. -/
theorem retained {Q Y R m : ℕ} {A B : Finset ℕ}
    (g : Greedy true Q A) (g' : Greedy true (Q+1) B)
    (hy : 2 ≤ Y) (fr : Saturation.Frozen Q Y) (wait : Delay Q R A)
    (hm : m ∈ A) (cut : Q+1-m < R + 4*(Y+1)) :
    m ∈ B ↔ m.Coprime (Q+1) := by
  refine ⟨fun h => g'.2.1 _ h rfl, ?_⟩
  intro cp
  by_contra miss
  obtain ⟨pos,lt⟩ := mem_Ico.mp (g.1.1 hm)
  obtain ⟨b,hb,mb,bad⟩ := earlier g' pos (by omega) cp miss
  have bl := (mem_Ico.mp (g'.1.1 hb)).2
  have cm := g.2.1 _ hm rfl
  have ne : b ≠ Q := by rintro rfl; exact bad cm
  have cb := avoid (Q := Q) g' (by omega) le_rfl hb (by omega)
  have dist := apart hy fr cm cb mb bad
  have bn : b ∉ A := fun h => bad (g.1.2 hm h (by omega))
  have := release_delay g g' hy fr wait hb (by omega) bn
  omega

/-- Direct losses, over the entire scan, have vanishing harmonic cost.
Each consumes a different large prime of the new anchor. -/
theorem direct_cost {Y t : ℕ} {A D : Finset ℕ}
    (g : Greedy true (primorial Y) A) (hy : 2 ≤ Y)
    (ht : 0 < t) (scale : 4^t ≤ Y+1)
    (sub : D ⊆ A) (bad : ∀ m ∈ D, ¬ m.Coprime (primorial Y+1)) :
    t * D.card ≤ Y ∧ weight (primorial Y) D ≤ 1 / (2 * (t:ℝ)) := by
  let Q := primorial Y
  have fr : Saturation.Frozen Q Y :=
    fun _ hp h => (Nat.Prime.dvd_primorial_iff hp).mpr h
  have wit : ∀ m ∈ D, ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ Q+1 :=
    fun m hm => Nat.Prime.not_coprime_iff_dvd.mp (bad m hm)
  choose! p hp using wit
  have size : D.card ≤ (Q+1).primeFactors.card := by
    apply card_le_card_of_injOn p
    · intro m hm
      exact Nat.mem_primeFactors.mpr ⟨(hp m hm).1,(hp m hm).2.2,by omega⟩
    · intro m hm b hb eq
      by_contra ne
      have pb : p m ∣ b := by rw [eq]; exact (hp b hb).2.1
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p m,(hp m hm).1,(hp m hm).2.1,pb⟩) (g.1.2 (sub hm) (sub hb) ne)
  have large : ∀ r ∈ (Q+1).primeFactors, 4^t ≤ r := by
    intro r hr
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
    by_contra! h
    have d := Nat.dvd_sub dv (fr r pr (by omega))
    exact pr.not_dvd_one (by simpa using d)
  have count : t * D.card ≤ Y := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (4:ℕ))).mp
    calc
      4^(t * D.card) = (4^t)^D.card := pow_mul _ _ _
      _ ≤ (4^t)^((Q+1).primeFactors.card) := Nat.pow_le_pow_right (by positivity) size
      _ = ∏ _r ∈ (Q+1).primeFactors, (4:ℕ)^t := by rw [prod_const]
      _ ≤ ∏ r ∈ (Q+1).primeFactors, r := Finset.prod_le_prod large
      _ ≤ Q+1 := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
      _ ≤ 4^Y := primorial_lt_four_pow Y (by omega)
  refine ⟨count, ?_⟩
  calc
    weight (primorial Y) D ≤ ∑ _m ∈ D, (1:ℝ) / (2 * Y) := by
      apply sum_le_sum
      intro m hm
      have := basic_delay g hy fr m (sub hm) (bad m hm)
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show 2 * Y ≤ primorial Y - m by omega)
    _ ≤ 1 / (2 * (t:ℝ)) := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (t:ℝ) * (D.card:ℝ) ≤ Y by exact_mod_cast count]

/-- At the original weights, every subset of the stable window survives
at the next endpoint up to the global direct-loss budget. -/
theorem common_mass {Y t : ℕ} {A B S : Finset ℕ}
    (g : Greedy true (primorial Y) A) (g' : Greedy true (primorial Y+1) B)
    (hy : 2 ≤ Y) (ht : 0 < t) (scale : 4^t ≤ Y+1) (sub : S ⊆ A)
    (cut : ∀ m ∈ S, primorial Y+1-m < 6*(Y+1)) :
    weight (primorial Y) S ≤ weight (primorial Y) (S ∩ B) + 1 / (2 * (t:ℝ)) := by
  have fr : Saturation.Frozen (primorial Y) Y :=
    fun _ hp h => (Nat.Prime.dvd_primorial_iff hp).mpr h
  have inc : S ∩ B ⊆ S := inter_subset_left
  have cost := (direct_cost g hy ht scale (D := S \ (S ∩ B))
    (fun _ h => sub (mem_sdiff.mp h).1) (by
      intro m hm cp
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hm
      have := cut m hs
      exact hn (mem_inter.mpr ⟨hs,(retained g g' hy fr (basic_delay g hy fr)
        (sub hs) (by omega)).mpr cp⟩))).2
  have split : weight (primorial Y) (S \ (S ∩ B)) + weight (primorial Y) (S ∩ B) =
      weight (primorial Y) S := sum_sdiff inc
  linarith

/-- The new unit term pays for all denominator changes, even for a
sparse subset. Keep the unused endpoint term from the telescope. -/
theorem shift_credit {Q : ℕ} {S B : Finset ℕ}
    (below : ∀ m ∈ S, m < Q) (sub : S ⊆ B) (hq : Q ∈ B) :
    weight Q S + 1 / ((Q+1:ℕ):ℝ) ≤ weight (Q+1) B := by
  let f := fun d : ℕ => (1:ℝ) / ((d+1:ℕ):ℝ)
  let T := S.image fun m => Q-1-m
  have inj : Set.InjOn (fun m => Q-1-m) (S : Set ℕ) := by
    intro x hx y hy eq
    have := below x hx
    have := below y hy
    change Q-1-x = Q-1-y at eq
    omega
  have inc : T ⊆ range Q := by
    intro d hd
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    have := below m hm
    exact mem_range.mpr (by omega)
  have loss : weight Q S - weight (Q+1) S ≤ 1 - 1 / ((Q+1:ℕ):ℝ) := by
    calc
      _ = ∑ d ∈ T, (f d - f (d+1)) := by
        unfold weight T
        rw [sum_image inj, ← sum_sub_distrib]
        apply sum_congr rfl
        intro m hm
        have := below m hm
        unfold f
        rw [show Q-1-m+1 = Q-m by omega, show Q-m+1 = Q+1-m by omega]
      _ ≤ ∑ d ∈ range Q, (f d - f (d+1)) := by
        apply sum_le_sum_of_subset_of_nonneg inc
        intro d _ _
        apply sub_nonneg.mpr
        unfold f
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.le_succ (d+1)
      _ = _ := by rw [sum_range_sub']; simp [f]
  have ne : Q ∉ S := fun h => (lt_irrefl Q) (below Q h)
  have pay : 1 + weight (Q+1) S ≤ weight (Q+1) B := by
    refine le_trans (b := weight (Q+1) (insert Q S)) ?_
      (sum_le_sum_of_subset_of_nonneg (insert_subset hq sub) (by intros; positivity))
    unfold weight
    rw [sum_insert ne]
    simp
  linarith

/-- Transfer to the actual successor weight. Only indirect losses
require a cutoff, so the same inequality holds globally if none occur. -/
theorem successor_mass {Y t : ℕ} {A B S : Finset ℕ}
    (g : Greedy true (primorial Y) A) (g' : Greedy true (primorial Y+1) B)
    (hy : 2 ≤ Y) (ht : 0 < t) (scale : 4^t ≤ Y+1) (sub : S ⊆ A)
    (cut : ∀ m ∈ S, primorial Y+1-m < 6*(Y+1)) :
    weight (primorial Y) S + 1 / ((primorial Y+1:ℕ):ℝ) ≤
      weight (primorial Y+1) B + 1 / (2 * (t:ℝ)) := by
  have hq : primorial Y ∈ B :=
    (center g' (Nat.le_succ _) le_rfl (primorial_pos Y)).resolve_left (by omega)
  have credit := shift_credit (Q := primorial Y) (S := S ∩ B)
    (fun _ h => (mem_Ico.mp (g.1.1 (sub (mem_inter.mp h).1))).2) inter_subset_right hq
  linarith [common_mass g g' hy ht scale sub cut]


/-- Primes of a missing translate still unused at its turn in the
opposite scan. This uses only the prefix above b and its anchor. -/
noncomputable def unused (n : ℕ) (A : Finset ℕ) (b : ℕ) : Finset ℕ := by
  classical
  exact b.primeFactors.filter fun p => ¬ p ∣ n ∧ ∀ c ∈ A, b < c → ¬ p ∣ c

/-- The incoming conflict has already spent at least one prime. -/
theorem spent {n b : ℕ} {A : Finset ℕ} (g : Greedy true n A)
    (pos : 0 < b) (lt : b < n) (miss : b ∉ A) :
    (unused n A b).card < b.primeFactors.card := by
  classical
  unfold unused
  apply card_lt_card
  refine ⟨filter_subset _ _, ?_⟩
  intro all
  apply miss
  apply g.2.2 _ (mem_Ico.mpr ⟨pos,lt⟩)
  · intro _
    by_contra bad
    obtain ⟨p,hp,pb,pn⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact (mem_filter.mp (all (Nat.mem_primeFactors.mpr ⟨hp,pb,pos.ne'⟩))).2.1 pn
  · intro c hc bc
    by_contra bad
    obtain ⟨p,hp,pb,pc⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact (mem_filter.mp (all (Nat.mem_primeFactors.mpr ⟨hp,pb,pos.ne'⟩))).2.2 c hc bc pc

def stride (Q p : ℕ) := if 2 ∣ Q then 2*p else p

private theorem spacing {Q m b p : ℕ} (cm : m.Coprime Q) (cb : b.Coprime Q)
    (mb : m < b) (pm : p ∣ m) (pb : p ∣ b) : stride Q p ≤ b-m := by
  have d := Nat.dvd_sub pb pm
  have := Nat.le_of_dvd (show 0 < b-m by omega) d
  unfold stride
  split
  · rename_i two
    have om : ¬ 2 ∣ m := fun t =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,t,two⟩) cm
    have ob : ¬ 2 ∣ b := fun t =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,t,two⟩) cb
    have op : ¬ 2 ∣ p := fun t => om (dvd_trans t pm)
    have := Nat.le_of_dvd (show 0 < b-m-p by omega) (Nat.dvd_sub d (dvd_refl p))
    omega
  · assumption

noncomputable def capacity (Q n : ℕ) (A : Finset ℕ) (b : ℕ) : ℝ :=
  ∑ p ∈ unused n A b, 1 / ((Q-b + stride Q p : ℕ) : ℝ)

/-- Only the part exceeding the replacing term is charged. -/
noncomputable def excess (Q n : ℕ) (A : Finset ℕ) (b : ℕ) : ℝ :=
  max 0 (capacity Q n A b - 1 / ((Q-b : ℕ) : ℝ))

theorem no_branch {Q n b : ℕ} {A : Finset ℕ} (g : Greedy true n A)
    (pos : 0 < b) (lt : b < n) (miss : b ∉ A) (cut : b < Q)
    (small : b.primeFactors.card ≤ 2) : excess Q n A b = 0 := by
  have := spent g pos lt miss
  have size : (unused n A b).card ≤ 1 := by omega
  have le : capacity Q n A b ≤ 1 / ((Q-b : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _p ∈ unused n A b, (1:ℝ) / ((Q-b : ℕ) : ℝ) := by
        apply sum_le_sum
        intro p _
        have h : 0 < Q-b := by omega
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.le_add_right (Q-b) (stride Q p)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast size)
  exact max_eq_left (sub_nonpos.mpr le)

/-- A prime is charged at most once even when the losses come from
different depths. The price can depend on both blocker and prime. -/
private theorem charge_by {Q n : ℕ} {A D U : Finset ℕ} (g : Greedy true n A)
    (sub : D ⊆ A) (price : ℕ → ℕ → ℝ) (nn : ∀ b p, 0 ≤ price b p)
    (hit : ∀ m ∈ D, ∃ b ∈ U, m < b ∧ ∃ p : ℕ,
      p.Prime ∧ p ∣ m ∧ p ∣ b ∧ 1 / ((Q-m:ℕ):ℝ) ≤ price b p) :
    weight Q D ≤ ∑ b ∈ U, ∑ p ∈ unused n A b, price b p := by
  classical
  choose! b hb using hit
  have wit : ∀ m ∈ D, ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ b m ∧
      1 / ((Q-m:ℕ):ℝ) ≤ price (b m) p := fun m hm => (hb m hm).2.2
  choose! p hp using wit
  let e : ℕ → (Σ _ : ℕ, ℕ) := fun m => ⟨b m,p m⟩
  have inj : Set.InjOn e (D : Set ℕ) := by
    intro x hx y hy eq
    have same : p x = p y := congrArg (fun z : (Σ _ : ℕ, ℕ) => z.2) eq
    by_contra ne
    have py : p x ∣ y := by rw [same]; exact (hp y hy).2.1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p x,(hp x hx).1,(hp x hx).2.1,py⟩)
      (g.1.2 (sub hx) (sub hy) ne)
  unfold weight
  rw [sum_sigma']
  refine sum_le_sum_of_injOn e inj ?_ ?_ (by intros; apply nn)
  · intro z hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,mb,_⟩ := hb m hm
    obtain ⟨pr,pm,pb,_⟩ := hp m hm
    change (⟨b m,p m⟩ : Σ _ : ℕ, ℕ) ∈ U.sigma (unused n A)
    refine mem_sigma.mpr ⟨hu,?_⟩
    unfold unused
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,pb,(lt_of_le_of_lt (Nat.zero_le m) mb).ne'⟩,?_,?_⟩
    · exact fun pn => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,pr,pm,pn⟩)
        (g.2.1 _ (sub hm) rfl)
    · intro c hc bc pc
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,pr,pm,pc⟩)
        (g.1.2 (sub hm) hc (ne_of_lt (lt_trans mb bc)))
  · exact fun m hm => (hp m hm).2.2.2

/-- Simultaneous charge for arbitrary subsets of losses across all
depths. Different children cannot use the same outgoing prime. -/
theorem chain_charge {Q n : ℕ} {A D U : Finset ℕ} (g : Greedy true n A)
    (sub : D ⊆ A) (clean : ∀ m ∈ D, m.Coprime Q)
    (valid : ∀ b ∈ U, b < Q ∧ b.Coprime Q)
    (hit : ∀ m ∈ D, ∃ b ∈ U, m < b ∧ ¬ m.Coprime b) :
    weight Q D ≤ ∑ b ∈ U, capacity Q n A b := by
  refine charge_by g sub (fun b p => 1 / ((Q-b + stride Q p:ℕ):ℝ))
    (by intros; positivity) ?_
  intro m hm
  obtain ⟨b,hu,mb,bad⟩ := hit m hm
  obtain ⟨p,pr,pm,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  refine ⟨b,hu,mb,p,pr,pm,pb,?_⟩
  have h := valid b hu
  have := spacing (clean m hm) h.2 mb pm pb
  have pos : 0 < Q-b + stride Q p := by omega
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (show Q-b + stride Q p ≤ Q-m by omega)

/-- New selections below the shared center. -/
def gains (Q : ℕ) (A B : Finset ℕ) := (B.erase Q) \ A

def indirect (Q : ℕ) (A B : Finset ℕ) :=
  (A \ B).filter fun m => m.Coprime (Q+1)

/-- The two directions use the same translates and the same weights.
The reverse direction charges releases to all losses, including roots. -/
theorem both_charges {Q : ℕ} {A B : Finset ℕ}
    (g : Greedy true Q A) (g' : Greedy true (Q+1) B) :
    weight Q (indirect Q A B) ≤ ∑ b ∈ gains Q A B, capacity Q Q A b ∧
    weight Q (gains Q A B) ≤ ∑ b ∈ A \ B, capacity Q (Q+1) B b := by
  have old : ∀ b ∈ A, b < Q ∧ b.Coprime Q :=
    fun b h => ⟨(mem_Ico.mp (g.1.1 h)).2,g.2.1 b h rfl⟩
  have fresh : ∀ b ∈ gains Q A B, b ∈ B ∧ b < Q ∧ b.Coprime Q := by
    intro b h
    obtain ⟨ne,hb⟩ := mem_erase.mp (mem_sdiff.mp h).1
    have := (mem_Ico.mp (g'.1.1 hb)).2
    have lt : b < Q := by omega
    exact ⟨hb,lt,avoid (Q := Q) g' (by omega) le_rfl hb lt⟩
  constructor
  · have sub : indirect Q A B ⊆ A := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
    apply chain_charge g sub (fun _ h => (old _ (sub h)).2) (fun _ h => (fresh _ h).2)
    intro m hm
    obtain ⟨diff,cp⟩ := mem_filter.mp hm
    obtain ⟨ha,miss⟩ := mem_sdiff.mp diff
    obtain ⟨pos,lt⟩ := mem_Ico.mp (g.1.1 ha)
    obtain ⟨b,hb,mb,bad⟩ := earlier g' pos (by omega) cp miss
    have ne : b ≠ Q := by rintro rfl; exact bad (g.2.1 _ ha rfl)
    exact ⟨b,mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,hb⟩,
      fun h => bad (g.1.2 ha h mb.ne)⟩,mb,bad⟩
  · apply chain_charge g' (fun _ h => (fresh _ h).1) (fun _ h => (fresh _ h).2.2)
      (fun _ h => old _ (mem_sdiff.mp h).1)
    intro m hm
    obtain ⟨hb,lt,cm⟩ := fresh _ hm
    obtain ⟨b,ha,mb,bad⟩ := earlier g (mem_Ico.mp (g'.1.1 hb)).1 lt cm (mem_sdiff.mp hm).2
    exact ⟨b,mem_sdiff.mpr ⟨ha,fun h => bad (g'.1.2 hb h mb.ne)⟩,mb,bad⟩

/-- No age cutoff. The sole extra cost beyond direct losses is
positive excess at newly released translates with at least three primes. -/
theorem global_transfer {Y t : ℕ} {A B : Finset ℕ}
    (g : Greedy true (primorial Y) A) (g' : Greedy true (primorial Y+1) B)
    (hy : 2 ≤ Y) (ht : 0 < t) (scale : 4^t ≤ Y+1) :
    weight (primorial Y) A + 1 / ((primorial Y+1:ℕ):ℝ) ≤
      weight (primorial Y+1) B + 1 / (2 * (t:ℝ)) +
        ∑ b ∈ (gains (primorial Y) A B).filter (fun b => 3 ≤ b.primeFactors.card),
          excess (primorial Y) (primorial Y) A b := by
  let Q := primorial Y
  let U := gains Q A B
  let D := indirect Q A B
  let T := B.erase Q
  have inc : D ⊆ A \ B := filter_subset _ _
  have cost := (direct_cost g hy ht scale (D := (A \ B) \ D)
    (fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1) (by
      intro m hm cp
      exact (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨(mem_sdiff.mp hm).1,cp⟩))).2
  have split : weight Q ((A \ B) \ D) + weight Q D = weight Q (A \ B) := sum_sdiff inc
  have charge : weight Q D ≤ weight Q U +
      ∑ b ∈ U.filter (fun b => 3 ≤ b.primeFactors.card), excess Q Q A b := by
    refine le_trans (both_charges g g').1 ?_
    unfold weight
    rw [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro b hb
    obtain ⟨inT,miss⟩ := mem_sdiff.mp hb
    obtain ⟨ne,inB⟩ := mem_erase.mp inT
    obtain ⟨pos,lt⟩ := mem_Ico.mp (g'.1.1 inB)
    have cut : b < Q := by unfold Q; omega
    have pay : capacity Q Q A b - 1 / ((Q-b:ℕ):ℝ) ≤ excess Q Q A b := le_max_right _ _
    split
    · linarith
    · rename_i small
      have z := no_branch g pos cut miss cut (by omega)
      change excess Q Q A b = 0 at z
      linarith
  have hq : Q ∈ B := (center g' (Nat.le_succ _) le_rfl (primorial_pos Y)).resolve_left (by omega)
  have below : ∀ b ∈ T, b < Q := by
    intro b hb
    obtain ⟨ne,h⟩ := mem_erase.mp hb
    have := (mem_Ico.mp (g'.1.1 h)).2
    change b < Q+1 at this
    omega
  have credit := shift_credit below (erase_subset Q B) hq
  have eq : A \ B = A \ T := by
    ext m
    by_cases ha : m ∈ A
    · have ne : m ≠ Q := (mem_Ico.mp (g.1.1 ha)).2.ne
      simp [T,ha,ne]
    · simp [ha]
  have balance : weight Q (A \ B) + weight Q T = weight Q U + weight Q A := by
    rw [eq]
    unfold weight U gains T
    rw [← sum_union disjoint_sdiff_self_left, ← sum_union disjoint_sdiff_self_left,
      sdiff_union_self_eq_union, sdiff_union_self_eq_union, union_comm]
  change weight Q A + 1 / ((Q+1:ℕ):ℝ) ≤ weight (Q+1) B + 1 / (2 * (t:ℝ)) +
    ∑ b ∈ U.filter (fun b => 3 ≤ b.primeFactors.card), excess Q Q A b
  change weight Q ((A \ B) \ D) ≤ 1 / (2 * (t:ℝ)) at cost
  linarith

private theorem square_sum {Q Y : ℕ} {U : Finset ℕ} (hy : 0 < Y)
    (far : ∀ b ∈ U, Y < Q-b) :
    (∑ b ∈ U, (1:ℝ) / (((Q-b)^2:ℕ):ℝ)) ≤ 1 / (Y:ℝ) := by
  let f := fun i : ℕ => (1:ℝ) / ((Y:ℝ)+i)
  let e := fun b : ℕ => Q-b-Y-1
  have inj : Set.InjOn e (U : Set ℕ) := by
    intro b hb c hc eq
    have := far b hb
    have := far c hc
    unfold e at eq
    omega
  calc
    _ ≤ ∑ i ∈ range Q, (f i - f (i+1)) := by
      refine sum_le_sum_of_injOn e inj ?_ ?_ ?_
      · intro i hi
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
        have := far b hb
        exact mem_range.mpr (by unfold e; omega)
      · intro b hb
        have := far b hb
        have eq : Q-b = Y+e b+1 := by unfold e; omega
        rw [eq]
        unfold f
        push_cast
        rw [← add_assoc (Y:ℝ) (e b:ℝ) 1]
        have pos : 0 < (Y:ℝ)+(e b:ℝ) := by positivity
        field_simp
        nlinarith
      · intro i _ _
        apply sub_nonneg.mpr
        unfold f
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        linarith
    _ ≤ _ := by
      rw [sum_range_sub']
      have h : 0 ≤ f Q := by unfold f; positivity
      simpa [f] using sub_le_self (f 0) h

/-- All indirect losses with any new blocker at most the square root
of their offset. This bound has no successor-weight hypothesis. -/
theorem long_jumps {Y t : ℕ} {A B D : Finset ℕ}
    (g : Greedy true (primorial Y) A) (g' : Greedy true (primorial Y+1) B)
    (hy : 2 ≤ Y) (ht : 0 < t) (scale : 4^t ≤ Y+1)
    (sub : D ⊆ A)
    (hit : ∀ m ∈ D, ∃ b ∈ gains (primorial Y) A B, m < b ∧ ¬ m.Coprime b ∧
      (primorial Y-b)^2 ≤ primorial Y-m) :
    weight (primorial Y) D ≤ 1 / (t:ℝ) := by
  let Q := primorial Y
  let U := gains Q A B
  let w := fun b : ℕ => (1:ℝ) / (((Q-b)^2:ℕ):ℝ)
  have fr : Saturation.Frozen Q Y :=
    fun _ hp h => (Nat.Prime.dvd_primorial_iff hp).mpr h
  have info : ∀ b ∈ U, Y < Q-b ∧ t * (unused Q A b).card ≤ Y := by
    intro b hb
    obtain ⟨inT,miss⟩ := mem_sdiff.mp hb
    obtain ⟨ne,inB⟩ := mem_erase.mp inT
    obtain ⟨pos,lt⟩ := mem_Ico.mp (g'.1.1 inB)
    change b < Q+1 at lt
    have cut : b < Q := by omega
    have delay := release_delay g g' hy fr (basic_delay g hy fr) inB cut miss
    change 2*(Y+1)+2*(Y+1) ≤ Q+1-b at delay
    refine ⟨by omega,?_⟩
    have large : ∀ p ∈ b.primeFactors, 4^t ≤ p := by
      intro p hp
      obtain ⟨pr,pb,_⟩ := Nat.mem_primeFactors.mp hp
      by_contra! h
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,pb,fr p pr (by omega)⟩)
        (avoid (Q := Q) g' (by omega) le_rfl inB cut)
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (4:ℕ))).mp
    calc
      4^(t * (unused Q A b).card) = (4^t)^((unused Q A b).card) := pow_mul _ _ _
      _ ≤ (4^t)^b.primeFactors.card :=
        Nat.pow_le_pow_right (by positivity) (spent g pos cut miss).le
      _ = ∏ _p ∈ b.primeFactors, (4:ℕ)^t := by rw [prod_const]
      _ ≤ ∏ p ∈ b.primeFactors, p := Finset.prod_le_prod large
      _ ≤ b := Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd _)
      _ ≤ 4^Y := cut.le.trans (primorial_lt_four_pow Y (by omega)).le
  have bill : weight Q D ≤ ∑ b ∈ U, ∑ _p ∈ unused Q A b, w b := by
    refine charge_by g sub (fun b _ => w b) (by intros; unfold w; positivity) ?_
    intro m hm
    obtain ⟨b,hb,mb,bad,le⟩ := hit m hm
    obtain ⟨p,pr,pm,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    refine ⟨b,hb,mb,p,pr,pm,pb,?_⟩
    have pos : 0 < Q-b := lt_of_le_of_lt (Nat.zero_le _) (info b hb).1
    unfold w
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast le
  apply (le_div_iff₀ (by positivity : 0 < (t:ℝ))).mpr
  calc
    _ ≤ (∑ b ∈ U, ∑ _p ∈ unused Q A b, w b) * (t:ℝ) :=
      mul_le_mul_of_nonneg_right bill (by positivity)
    _ ≤ (Y:ℝ) * ∑ b ∈ U, w b := by
      rw [sum_mul,mul_sum]
      apply sum_le_sum
      intro b hb
      rw [sum_const,nsmul_eq_mul,mul_comm _ (t:ℝ),← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by unfold w; positivity)
      exact_mod_cast (info b hb).2
    _ ≤ (Y:ℝ) * (1 / (Y:ℝ)) :=
      mul_le_mul_of_nonneg_left (square_sum (Y := Y) (Q := Q) (by omega)
        (fun b hb => (info b hb).1)) (by positivity)
    _ = 1 := by field_simp


/-- Every prime divisor is strictly above the square root of the offset.
The translate one satisfies this condition vacuously. -/
def Deep (Q m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → Q-m < p^2

noncomputable def deepSet (Q : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact A.filter (Deep Q)

/-- One square-summable bill across all scales, using only pairwise
coprimality and divisibility of the anchor through Y. -/
theorem shallow_cost {Q Y : ℕ} {A D : Finset ℕ}
    (g : Greedy true Q A) (hy : 0 < Y) (fr : Saturation.Frozen Q Y)
    (sub : D ⊆ A) (bad : ∀ m ∈ D, ¬ Deep Q m) :
    weight Q D ≤ 1 / (Y:ℝ) := by
  classical
  have wit : ∀ m ∈ D, ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p^2 ≤ Q-m := by
    intro m hm
    by_contra! h
    exact bad m hm h
  choose! p hp using wit
  let e := fun m => Q-p m
  have eq : ∀ m ∈ D, Q-e m = p m := by
    intro m hm
    obtain ⟨pos,lt⟩ := mem_Ico.mp (g.1.1 (sub hm))
    exact Nat.sub_sub_self ((Nat.le_of_dvd pos (hp m hm).2.1).trans lt.le)
  have inj : Set.InjOn e (D : Set ℕ) := by
    intro x hx y hy' he
    have same : p x = p y := by rw [← eq x hx, ← eq y hy', he]
    by_contra ne
    have py : p x ∣ y := by rw [same]; exact (hp y hy').2.1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p x,(hp x hx).1,(hp x hx).2.1,py⟩)
      (g.1.2 (sub hx) (sub hy') ne)
  have far : ∀ b ∈ D.image e, Y < Q-b := by
    intro b hb
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hb
    rw [eq m hm]
    by_contra! small
    exact selected_avoids_prime_of_dvd_n g (sub hm) (hp m hm).1
      (fr _ (hp m hm).1 small) (hp m hm).2.1
  refine le_trans ?_ (square_sum hy far)
  rw [sum_image inj]
  apply sum_le_sum
  intro m hm
  rw [eq m hm]
  have pos := (hp m hm).1.pos
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (hp m hm).2.2

/-- This reduction holds at every endpoint, with the same greedy set. -/
theorem deep_iff : FullDiverges true ↔
    Diverges true (fun Q A => weight Q (deepSet Q A)) := by
  classical
  have sub (Q : ℕ) (A : Finset ℕ) : deepSet Q A ⊆ A := filter_subset _ _
  constructor
  · intro h C
    obtain ⟨K,hK⟩ := h (C+1)
    refine ⟨K,?_⟩
    intro Q hQ A g
    have fr : Saturation.Frozen Q 1 := by
      intro p pr le
      have := pr.two_le
      omega
    have cost := shallow_cost g (Y := 1) (D := A \ deepSet Q A) (by decide) fr
      (fun _ hm => (mem_sdiff.mp hm).1) (by
        intro m hm deep
        exact (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨(mem_sdiff.mp hm).1,deep⟩))
    have bal : weight Q (A \ deepSet Q A) + weight Q (deepSet Q A) = weight Q A :=
      sum_sdiff (sub Q A)
    norm_num at cost
    change C < weight Q (deepSet Q A)
    linarith [hK Q hQ A g]
  · intro h C
    obtain ⟨K,hK⟩ := h C
    refine ⟨K,?_⟩
    intro Q hQ A g
    refine lt_of_lt_of_le (hK Q hQ A g) ?_
    exact sum_le_sum_of_subset_of_nonneg (sub Q A) (by intros; positivity)

def children (D : Finset ℕ) (b : ℕ) : Finset ℕ :=
  D.filter fun m => m < b ∧ ¬ m.Coprime b

/-- Test branching against the final surviving set, including every
incident blocker, even if a child has several possible parents. -/
def Dense (Q K : ℕ) (U R : Finset ℕ) : Prop :=
  ∀ b ∈ U, (children R b).Nonempty →
    (K:ℝ) * (1 / ((Q-b:ℕ):ℝ)) < weight Q (children R b)

/-- Repeatedly remove an affordable family. A removed parent can
never meet the residual set again, so its weight is spent only once. -/
theorem peel (Q K : ℕ) (U D : Finset ℕ) :
    ∃ R ⊆ D, Dense Q K U R ∧
      weight Q D ≤ (K:ℝ) * weight Q U + weight Q R := by
  by_cases ok : Dense Q K U D
  · exact ⟨D,Subset.rfl,ok,le_add_of_nonneg_left
      (mul_nonneg (by positivity) (weight_nonneg Q U))⟩
  have fail : ∃ b ∈ U, (children D b).Nonempty ∧
      weight Q (children D b) ≤ (K:ℝ) * (1 / ((Q-b:ℕ):ℝ)) := by
    by_contra! h
    exact ok h
  obtain ⟨b,hb,_,cheap⟩ := fail
  let E := children D b
  have inc : E ⊆ D := filter_subset _ _
  obtain ⟨R,sub,core,bill⟩ := peel Q K (U.erase b) (D \ E)
  refine ⟨R,fun _ h => (mem_sdiff.mp (sub h)).1,?_,?_⟩
  · intro c hc hit
    by_cases eq : c = b
    · subst c
      obtain ⟨m,hm⟩ := hit
      obtain ⟨hr,edge⟩ := mem_filter.mp hm
      obtain ⟨hd,out⟩ := mem_sdiff.mp (sub hr)
      exact (out (mem_filter.mpr ⟨hd,edge⟩)).elim
    exact core c (mem_erase.mpr ⟨eq,hc⟩) hit
  · have bal : weight Q (D \ E) + weight Q E = weight Q D := sum_sdiff inc
    have pay : weight Q U = 1 / ((Q-b:ℕ):ℝ) + weight Q (U.erase b) := by
      unfold weight
      exact (add_sum_erase _ _ hb).symm
    change (K:ℝ) * (1 / ((Q-b:ℕ):ℝ)) ≥ weight Q E at cheap
    rw [pay, mul_add]
    linarith
termination_by U.card
decreasing_by exact card_erase_lt_of_mem hb

/-- The residual branching is witnessed by distinct actual children
and distinct primes, in addition to the incoming spent prime. -/
theorem dense_rank {Q K b : ℕ} {A U R : Finset ℕ}
    (g : Greedy true Q A) (sub : R ⊆ A) (core : Dense Q K U R)
    (hb : b ∈ U) (cut : b < Q) (miss : b ∉ A) (hit : (children R b).Nonempty) :
    K < (children R b).card ∧ (children R b).card < b.primeFactors.card := by
  classical
  let S := children R b
  have many : K < S.card := by
    by_contra! small
    apply (not_le_of_gt (core b hb hit))
    calc
      weight Q S ≤ ∑ _m ∈ S, (1:ℝ) / ((Q-b:ℕ):ℝ) := by
        apply sum_le_sum
        intro m hm
        have mb := (mem_filter.mp hm).2.1
        have pos : 0 < Q-b := by omega
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (show Q-b ≤ Q-m by omega)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) (by positivity)
  obtain ⟨z,hz⟩ := hit
  have pos : 0 < b := lt_of_le_of_lt (Nat.zero_le z) (mem_filter.mp hz).2.1
  refine ⟨many,lt_of_le_of_lt ?_ (spent g pos cut miss)⟩
  have inc : S ⊆ A := fun _ h => sub (mem_filter.mp h).1
  have wit : ∀ m ∈ S, ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ b :=
    fun _ hm => Nat.Prime.not_coprime_iff_dvd.mp (mem_filter.mp hm).2.2
  choose! p hp using wit
  apply card_le_card_of_injOn p
  · intro m hm
    obtain ⟨pr,pm,pb⟩ := hp m hm
    have mb := (mem_filter.mp hm).2.1
    unfold unused
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,pb,pos.ne'⟩,?_,?_⟩
    · exact fun pn => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,pr,pm,pn⟩)
        (g.2.1 _ (inc hm) rfl)
    · intro c hc bc pc
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,pr,pm,pc⟩)
        (g.1.2 (inc hm) hc (ne_of_lt (lt_trans mb bc)))
  · intro x hx y hy eq
    by_contra ne
    have py : p x ∣ y := by rw [eq]; exact (hp y hy).2.1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p x,(hp x hx).1,(hp x hx).2.1,py⟩)
      (g.1.2 (inc hx) (inc hy) ne)

/-- Residual losses are deep, blocked, and strictly short at every
incident gain. All these properties refer to one and the same R. -/
def Residual (Q K : ℕ) (A B R : Finset ℕ) : Prop :=
  R ⊆ indirect Q A B ∧ Dense Q K (gains Q A B) R ∧
  ∀ m ∈ R, Deep Q m ∧ (∃ b ∈ gains Q A B, m < b ∧ ¬ m.Coprime b) ∧
    ∀ b ∈ gains Q A B, m < b → ¬ m.Coprime b → Q-m < (Q-b)^2


/-- Reciprocal mass of the available primes strictly below r, plus one.
Primes dividing the anchor never enter the bill. -/
noncomputable def pool (Q r : ℕ) : ℝ :=
  1 + ∑ p ∈ range r, if p.Prime ∧ ¬ p ∣ Q then (1:ℝ) / p else 0

noncomputable def fee (Q p : ℕ) : ℝ :=
  1 / pool Q p - 1 / pool Q (p+1)

private theorem pool_pos (Q r : ℕ) : 0 < pool Q r := by
  unfold pool
  apply add_pos_of_pos_of_nonneg zero_lt_one
  apply sum_nonneg
  intro p _
  split <;> positivity

private theorem fee_nonneg (Q p : ℕ) : 0 ≤ fee Q p := by
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le (pool_pos Q p)
  unfold pool
  rw [sum_range_succ, ← add_assoc]
  apply le_add_of_nonneg_right
  split <;> positivity

/-- The total charge uses each prime at most once, including across
unrelated scales and different branches of the same greedy scan. -/
theorem prime_budget {Q : ℕ} {A : Finset ℕ} (g : Greedy true Q A) :
    (∑ m ∈ A, ∑ p ∈ m.primeFactors, fee Q p) ≤ 1 - 1 / pool Q Q := by
  classical
  let e : (Σ _ : ℕ, ℕ) → ℕ := fun z => z.2
  have inj : Set.InjOn e (↑(A.sigma Nat.primeFactors) : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨m,p⟩ hm ⟨b,r⟩ hb eq
    change p = r at eq
    subst r
    obtain ⟨ma,hp⟩ := mem_sigma.mp hm
    obtain ⟨ba,hr⟩ := mem_sigma.mp hb
    have same : m = b := by
      by_contra ne
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,(Nat.mem_primeFactors.mp hp).1,
        (Nat.mem_primeFactors.mp hp).2.1,(Nat.mem_primeFactors.mp hr).2.1⟩)
        (g.1.2 ma ba ne)
    subst b
    rfl
  rw [sum_sigma']
  calc
    _ ≤ ∑ p ∈ range Q, fee Q p := by
      refine sum_le_sum_of_injOn e inj ?_ (fun _ _ => le_rfl) (fun p _ _ => fee_nonneg Q p)
      intro p hp
      obtain ⟨⟨m,r⟩,hm,rfl⟩ := mem_image.mp hp
      obtain ⟨ha,hr⟩ := mem_sigma.mp hm
      obtain ⟨pos,lt⟩ := mem_Ico.mp (g.1.1 ha)
      exact mem_range.mpr ((Nat.le_of_dvd pos (Nat.mem_primeFactors.mp hr).2.1).trans_lt lt)
    _ = _ := by
      unfold fee
      rw [sum_range_sub' (fun r => 1 / pool Q r)]
      simp [pool]

/-- A survivor costs more than the combined fees of all its primes. -/
def Tight (Q m : ℕ) : Prop :=
  (∑ p ∈ m.primeFactors, fee Q p) < 1 / ((Q-m:ℕ):ℝ)

noncomputable def tightSet (Q : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact A.filter (Tight Q)

theorem discarded {Q : ℕ} {A D : Finset ℕ} (g : Greedy true Q A)
    (sub : D ⊆ A) (bad : ∀ m ∈ D, ¬ Tight Q m) :
    weight Q D ≤ 1 - 1 / pool Q Q := by
  refine le_trans ?_ (prime_budget g)
  refine le_trans (b := ∑ m ∈ D, ∑ p ∈ m.primeFactors, fee Q p) ?_ ?_
  · exact sum_le_sum fun m hm => le_of_not_gt (bad m hm)
  · exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
      sum_nonneg fun p _ => fee_nonneg Q p

private theorem fee_formula {Q p : ℕ} (pr : p.Prime) (np : ¬ p ∣ Q) :
    fee Q p = 1 / ((p:ℝ) * pool Q p * pool Q (p+1)) := by
  have step : pool Q (p+1) = pool Q p + 1 / (p:ℝ) := by
    unfold pool
    rw [sum_range_succ, ite_eq_left ⟨pr,np⟩, add_assoc]
  have hp := pr.pos
  have u := pool_pos Q p
  have v := pool_pos Q (p+1)
  unfold fee
  field_simp at step ⊢
  linarith

/-- Every prime on every surviving edge obeys the same endpoint bound. -/
theorem tight_prime {Q m p : ℕ} {A : Finset ℕ} (g : Greedy true Q A)
    (hm : m ∈ A) (tight : Tight Q m) (pr : p.Prime) (pm : p ∣ m) :
    ((Q-m:ℕ):ℝ) < (p:ℝ) * pool Q p * pool Q (p+1) := by
  obtain ⟨pos,lt⟩ := mem_Ico.mp (g.1.1 hm)
  have np : ¬ p ∣ Q := fun dv => selected_avoids_prime_of_dvd_n g hm pr dv pm
  have low : fee Q p < 1 / ((Q-m:ℕ):ℝ) :=
    lt_of_le_of_lt (single_le_sum (f := fee Q) (fun r _ => fee_nonneg Q r)
      (show p ∈ m.primeFactors from Nat.mem_primeFactors.mpr ⟨pr,pm,by omega⟩)) tight
  rw [fee_formula pr np] at low
  have hp := pr.pos
  have u := pool_pos Q p
  have v := pool_pos Q (p+1)
  by_contra! he
  exact (not_le_of_gt low) (one_div_le_one_div_of_le (by positivity) he)

/-- Exact all-endpoint reduction, without assuming primorial centers. -/
theorem tight_iff : FullDiverges true ↔
    Diverges true (fun Q A => weight Q (tightSet Q A)) := by
  classical
  have sub (Q : ℕ) (A : Finset ℕ) : tightSet Q A ⊆ A := filter_subset _ _
  constructor
  · intro h C
    obtain ⟨K,hK⟩ := h (C+1)
    refine ⟨K,?_⟩
    intro Q hQ A g
    have cost := discarded g (D := A \ tightSet Q A)
      (fun _ hm => (mem_sdiff.mp hm).1) (by
        intro m hm good
        exact (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨(mem_sdiff.mp hm).1,good⟩))
    have bal : weight Q (A \ tightSet Q A) + weight Q (tightSet Q A) = weight Q A :=
      sum_sdiff (sub Q A)
    have v := pool_pos Q Q
    have save : 0 ≤ 1 / pool Q Q := by positivity
    change C < weight Q (tightSet Q A)
    linarith [hK Q hQ A g]
  · intro h C
    obtain ⟨K,hK⟩ := h C
    refine ⟨K,?_⟩
    intro Q hQ A g
    refine lt_of_lt_of_le (hK Q hQ A g) ?_
    exact sum_le_sum_of_subset_of_nonneg (sub Q A) (by intros; positivity)

private theorem filtered_simultaneous {Y t K : ℕ} {A B : Finset ℕ}
    (g : Greedy true (primorial Y) A) (g' : Greedy true (primorial Y+1) B)
    (hy : 2 ≤ Y) (ht : 0 < t) (scale : 4^t ≤ Y+1) (hk : 1 ≤ K) (F : Finset ℕ) :
    ∃ R, Residual (primorial Y) K A B R ∧ R ⊆ F ∧
      weight (primorial Y) A ≤ (K:ℝ) * weight (primorial Y+1) B +
        1 / (2 * (t:ℝ)) + 1 / (t:ℝ) + 1 / (Y:ℝ) + weight (primorial Y) (A \ F) + weight (primorial Y) R := by
  classical
  let Q := primorial Y
  let U := gains Q A B
  let D := indirect Q A B
  let S := D.filter (Deep Q)
  let L := S.filter fun m => ∃ b ∈ U, m < b ∧ ¬ m.Coprime b ∧ (Q-b)^2 ≤ Q-m
  have inc : D ⊆ A \ B := filter_subset _ _
  have sd : S ⊆ D := filter_subset _ _
  have ls : L ⊆ S := filter_subset _ _
  have da : D ⊆ A := fun _ h => (mem_sdiff.mp (inc h)).1
  have fr : Saturation.Frozen Q Y :=
    fun _ hp h => (Nat.Prime.dvd_primorial_iff hp).mpr h
  have cost : weight Q ((A \ B) \ D) ≤ 1 / (2 * (t:ℝ)) :=
    (direct_cost g hy ht scale (D := (A \ B) \ D)
      (fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1) (by
        intro m hm cp
        exact (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨(mem_sdiff.mp hm).1,cp⟩))).2
  have small : weight Q (D \ S) ≤ 1 / (Y:ℝ) :=
    shallow_cost g (by omega) fr (fun _ h => da (mem_sdiff.mp h).1) (by
      intro m hm cp
      exact (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨(mem_sdiff.mp hm).1,cp⟩))
  have far : weight Q L ≤ 1 / (t:ℝ) :=
    long_jumps g g' hy ht scale (fun _ h => da (sd (ls h))) (fun _ h => (mem_filter.mp h).2)
  let E := (S \ L) ∩ F
  have ei : E ⊆ S \ L := inter_subset_left
  have rest : weight Q ((S \ L) \ E) ≤ weight Q (A \ F) := by
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro m hm
    obtain ⟨hs,ne⟩ := mem_sdiff.mp hm
    exact mem_sdiff.mpr ⟨da (sd (mem_sdiff.mp hs).1),fun hf => ne (mem_inter.mpr ⟨hs,hf⟩)⟩
  have e4 : weight Q ((S \ L) \ E) + weight Q E = weight Q (S \ L) := sum_sdiff ei
  obtain ⟨R,inE,core,bill⟩ := peel Q K U E
  have sub : R ⊆ S \ L := fun _ h => ei (inE h)
  refine ⟨R,⟨fun _ h => sd (mem_sdiff.mp (sub h)).1,core,?_⟩,
    fun _ h => (mem_inter.mp (inE h)).2,?_⟩
  · intro m hm
    obtain ⟨hs,out⟩ := mem_sdiff.mp (sub hm)
    refine ⟨(mem_filter.mp hs).2,?_,?_⟩
    · obtain ⟨diff,cp⟩ := mem_filter.mp (sd hs)
      obtain ⟨ha,miss⟩ := mem_sdiff.mp diff
      obtain ⟨pos,lt⟩ := mem_Ico.mp (g.1.1 ha)
      obtain ⟨b,hb,mb,bad⟩ := earlier g' pos (by omega) cp miss
      have ne : b ≠ primorial Y := by rintro rfl; exact bad (g.2.1 _ ha rfl)
      exact ⟨b,mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,hb⟩,
        fun h => bad (g.1.2 ha h mb.ne)⟩,mb,bad⟩
    · intro b hb mb bad
      exact lt_of_not_ge fun le => out (mem_filter.mpr ⟨hs,b,hb,mb,bad,le⟩)
  · have e1 : weight Q ((A \ B) \ D) + weight Q D = weight Q (A \ B) := sum_sdiff inc
    have e2 : weight Q (D \ S) + weight Q S = weight Q D := sum_sdiff sd
    have e3 : weight Q (S \ L) + weight Q L = weight Q S := sum_sdiff ls
    let T := B.erase Q
    have hq : Q ∈ B := (center g' (Nat.le_succ _) le_rfl (primorial_pos Y)).resolve_left (by omega)
    have below : ∀ b ∈ T, b < Q := by
      intro b hb
      obtain ⟨ne,h⟩ := mem_erase.mp hb
      have := (mem_Ico.mp (g'.1.1 h)).2
      change b < Q+1 at this
      omega
    have credit : weight Q T ≤ weight (Q+1) B := by
      refine le_trans ?_ (shift_credit below (erase_subset Q B) hq)
      exact le_add_of_nonneg_right (by positivity)
    have eq : A \ B = A \ T := by
      ext m
      by_cases ha : m ∈ A
      · have ne : m ≠ Q := (mem_Ico.mp (g.1.1 ha)).2.ne
        simp [T,ha,ne]
      · simp [ha]
    have balance : weight Q (A \ B) + weight Q T = weight Q U + weight Q A := by
      rw [eq]
      unfold weight U gains T
      rw [← sum_union disjoint_sdiff_self_left, ← sum_union disjoint_sdiff_self_left,
        sdiff_union_self_eq_union, sdiff_union_self_eq_union, union_comm]
    have ut : weight Q U ≤ weight Q T :=
      sum_le_sum_of_subset_of_nonneg (show U ⊆ T from sdiff_subset) (by intros; positivity)
    have cross := mul_le_mul_of_nonneg_left ut
      (show (0:ℝ) ≤ (K:ℝ)-1 by exact sub_nonneg.mpr (by exact_mod_cast hk))
    have pay := mul_le_mul_of_nonneg_left credit (Nat.cast_nonneg (α := ℝ) K)
    change weight Q A ≤ (K:ℝ) * weight (Q+1) B + 1 / (2 * (t:ℝ)) +
      1 / (t:ℝ) + 1 / (Y:ℝ) + weight Q (A \ F) + weight Q R
    linarith only [e4,rest,cost,small,far,bill,e1,e2,e3,balance,cross,pay]

theorem simultaneous {Y t K : ℕ} {A B : Finset ℕ}
    (g : Greedy true (primorial Y) A) (g' : Greedy true (primorial Y+1) B)
    (hy : 2 ≤ Y) (ht : 0 < t) (scale : 4^t ≤ Y+1) (hk : 1 ≤ K) :
    ∃ R, Residual (primorial Y) K A B R ∧
      weight (primorial Y) A ≤ (K:ℝ) * weight (primorial Y+1) B +
        1 / (2 * (t:ℝ)) + 1 / (t:ℝ) + 1 / (Y:ℝ) + weight (primorial Y) R := by
  obtain ⟨R,h,_,le⟩ := filtered_simultaneous g g' hy ht scale hk A
  refine ⟨R,h,?_⟩
  simpa [weight] using le

/-- A single prime budget for all branches and all scales, paid
before peeling so the successor coefficient stays K. -/
theorem tight_simultaneous {Y t K : ℕ} {A B : Finset ℕ}
    (g : Greedy true (primorial Y) A) (g' : Greedy true (primorial Y+1) B)
    (hy : 2 ≤ Y) (ht : 0 < t) (scale : 4^t ≤ Y+1) (hk : 1 ≤ K) :
    ∃ R, Residual (primorial Y) K A B R ∧ (∀ m ∈ R, Tight (primorial Y) m) ∧
      weight (primorial Y) A ≤ (K:ℝ) * weight (primorial Y+1) B +
        1 / (2 * (t:ℝ)) + 1 / (t:ℝ) + 1 / (Y:ℝ) + (1 - 1 / pool (primorial Y) (primorial Y)) +
          weight (primorial Y) R := by
  classical
  obtain ⟨R,h,sub,le⟩ := filtered_simultaneous g g' hy ht scale hk (tightSet (primorial Y) A)
  have cost := discarded g (D := A \ tightSet (primorial Y) A)
    (fun _ hm => (mem_sdiff.mp hm).1) (by
      intro m hm good
      exact (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨(mem_sdiff.mp hm).1,good⟩))
  refine ⟨R,h,fun _ hm => (mem_filter.mp (sub hm)).2,?_⟩
  linarith only [cost,le]

/-- Distinct surviving children consume distinct prime divisors of
the same blocker. This confines the entire residual set to a prefix. -/
theorem residual_power {Q K m : ℕ} {A B R : Finset ℕ}
    (g : Greedy true Q A) (g' : Greedy true (Q+1) B)
    (h : Residual Q K A B R) (hm : m ∈ R) : (Q-m)^(K+1) ≤ Q^4 := by
  classical
  have sub : R ⊆ A := fun _ hx => (mem_sdiff.mp (mem_filter.mp (h.1 hx)).1).1
  obtain ⟨_,⟨b,hb,mb,bad⟩,short⟩ := h.2.2 m hm
  obtain ⟨inT,miss⟩ := mem_sdiff.mp hb
  obtain ⟨ne,inB⟩ := mem_erase.mp inT
  obtain ⟨pos,lt⟩ := mem_Ico.mp (g'.1.1 inB)
  have cut : b < Q := by omega
  let S := children R b
  have many : K < S.card := (dense_rank g sub h.2.1 hb cut miss
    ⟨m,mem_filter.mpr ⟨hm,mb,bad⟩⟩).1
  have wit : ∀ x ∈ S, ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ b :=
    fun _ hx => Nat.Prime.not_coprime_iff_dvd.mp (mem_filter.mp hx).2.2
  choose! p hp using wit
  have inc : S ⊆ R := fun _ hx => (mem_filter.mp hx).1
  have inj : Set.InjOn p (S : Set ℕ) := by
    intro x hx y hy eq
    by_contra diff
    have py : p x ∣ y := by rw [eq]; exact (hp y hy).2.1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p x,(hp x hx).1,(hp x hx).2.1,py⟩)
      (g.1.2 (sub (inc hx)) (sub (inc hy)) diff)
  have pack : (∏ x ∈ S, p x) ≤ Q := by
    have incl : S.image p ⊆ b.primeFactors := by
      intro r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      exact Nat.mem_primeFactors.mpr ⟨(hp x hx).1,(hp x hx).2.2,by omega⟩
    calc
      _ = ∏ r ∈ S.image p, r := by rw [prod_image inj]
      _ ≤ ∏ r ∈ b.primeFactors, r := prod_le_prod_of_subset_of_one_le incl
        (fun _ hr _ => (Nat.mem_primeFactors.mp hr).1.one_le)
      _ ≤ b := Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd _)
      _ ≤ Q := cut.le
  have edge : ∀ x ∈ S, Q-b ≤ p x ^ 2 := by
    intro x hx
    have xb := (mem_filter.mp hx).2.1
    have := (h.2.2 x (inc hx)).1 (p x) (hp x hx).1 (hp x hx).2.1
    omega
  have bound : (Q-b)^(K+1) ≤ Q^2 := by
    calc
      _ ≤ (Q-b)^S.card := Nat.pow_le_pow_right (by omega) many
      _ = ∏ _x ∈ S, (Q-b) := by rw [prod_const]
      _ ≤ ∏ x ∈ S, p x ^ 2 := Finset.prod_le_prod edge
      _ = (∏ x ∈ S, p x)^2 := by simp only [pow_two, prod_mul_distrib]
      _ ≤ Q^2 := Nat.pow_le_pow_left pack 2
  calc
    _ ≤ ((Q-b)^2)^(K+1) := Nat.pow_le_pow_left (short b hb mb bad).le _
    _ = ((Q-b)^(K+1))^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2]
    _ ≤ (Q^2)^2 := Nat.pow_le_pow_left bound _
    _ = Q^4 := (pow_mul Q 2 2).symm

/-- A full tail estimate, valid simultaneously for every fixed K ≥ 1.
The strict boundary leaves equality in the residual prefix. -/
theorem power_tail {Y t K : ℕ} {A B : Finset ℕ}
    (g : Greedy true (primorial Y) A) (g' : Greedy true (primorial Y+1) B)
    (hy : 2 ≤ Y) (ht : 0 < t) (scale : 4^t ≤ Y+1) (hk : 1 ≤ K) :
    weight (primorial Y) (A.filter fun m => (primorial Y)^4 < (primorial Y-m)^(K+1)) ≤
      (K:ℝ) * weight (primorial Y+1) B + 1 / (2 * (t:ℝ)) + 1 / (t:ℝ) + 1 / (Y:ℝ) := by
  obtain ⟨R,h,le⟩ := simultaneous g g' hy ht scale hk
  have sub : R ⊆ A := fun _ hx => (mem_sdiff.mp (mem_filter.mp (h.1 hx)).1).1
  have bal : weight (primorial Y) (A \ R) + weight (primorial Y) R =
      weight (primorial Y) A := sum_sdiff sub
  refine le_trans (b := weight (primorial Y) (A \ R)) ?_ (by linarith)
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro m hm
  obtain ⟨ha,gt⟩ := mem_filter.mp hm
  exact mem_sdiff.mpr ⟨ha,fun hr => (not_le_of_gt gt) (residual_power g g' h hr)⟩

/-- Index changes by the same translate. Omit Q itself, which is
the new unit term. -/
def changes (Q : ℕ) (A B : Finset ℕ) := (A \ B) ∪ gains Q A B

private theorem owner_unique {n b p : ℕ} {A : Finset ℕ}
    (g : Greedy true n A) (hb : b ∈ A) (pr : p.Prime) (pb : p ∣ b) :
    ∀ x ∈ A, p ∣ x → b ≤ x := by
  intro x hx px
  by_contra! lt
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,px,pb⟩) (g.1.2 hx hb lt.ne)

/-- One injection across the two directions. A label belongs to the
smaller translate carrying that prime across the two scans. -/
theorem change_labels {Q : ℕ} {A B : Finset ℕ}
    (g : Greedy true Q A) (g' : Greedy true (Q+1) B) (even : 2 ∣ Q) :
    ∃ p : ℕ → ℕ, Set.InjOn p (changes Q A B : Set ℕ) ∧
      ∀ m ∈ changes Q A B, (p m).Prime ∧ p m ∣ m ∧ ¬ p m ∣ Q ∧
        2 * p m ≤ Q+1-m := by
  classical
  have wit : ∀ m ∈ changes Q A B, ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬ p ∣ Q ∧
      2*p ≤ Q+1-m ∧ ∀ x ∈ A ∪ B, p ∣ x → m ≤ x := by
    intro m hm
    rcases mem_union.mp hm with loss | gain
    · obtain ⟨ha,miss⟩ := mem_sdiff.mp loss
      obtain ⟨pos,lt⟩ := mem_Ico.mp (g.1.1 ha)
      have cm := g.2.1 _ ha rfl
      by_cases cp : m.Coprime (Q+1)
      · obtain ⟨b,hb,mb,bad⟩ := earlier g' pos (by omega) cp miss
        obtain ⟨p,pr,pm,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
        have ne : b ≠ Q := by rintro rfl; exact bad cm
        have := (mem_Ico.mp (g'.1.1 hb)).2
        have cb := avoid (Q := Q) g' (by omega) le_rfl hb (by omega)
        have gap' := spacing cm cb mb pm pb
        rw [stride,ite_eq_left even] at gap'
        refine ⟨p,pr,pm,fun d => selected_avoids_prime_of_dvd_n g ha pr d pm,by omega,?_⟩
        intro x hx px
        rcases mem_union.mp hx with h | h
        · exact owner_unique g ha pr pm x h px
        · exact mb.le.trans (owner_unique g' hb pr pb x h px)
      · obtain ⟨p,pr,pm,pq⟩ := Nat.Prime.not_coprime_iff_dvd.mp cp
        have cq : (Q+1).Coprime Q :=
          (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right Q)).symm
        have gap' := spacing cm cq (by omega) pm pq
        rw [stride,ite_eq_left even] at gap'
        refine ⟨p,pr,pm,fun d => selected_avoids_prime_of_dvd_n g ha pr d pm,gap',?_⟩
        intro x hx px
        rcases mem_union.mp hx with h | h
        · exact owner_unique g ha pr pm x h px
        · exact (selected_avoids_prime_of_dvd_n g' h pr pq px).elim
    · obtain ⟨inT,miss⟩ := mem_sdiff.mp gain
      obtain ⟨ne,hb⟩ := mem_erase.mp inT
      obtain ⟨pos,lt⟩ := mem_Ico.mp (g'.1.1 hb)
      have cm := avoid (Q := Q) g' (by omega) le_rfl hb (by omega)
      obtain ⟨b,ha,mb,bad⟩ := earlier g pos (by omega) cm miss
      obtain ⟨p,pr,pm,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      have := (mem_Ico.mp (g.1.1 ha)).2
      have gap' := spacing cm (g.2.1 _ ha rfl) mb pm pb
      rw [stride,ite_eq_left even] at gap'
      refine ⟨p,pr,pm,fun d => selected_avoids_prime_of_dvd_n g ha pr d pb,by omega,?_⟩
      intro x hx px
      rcases mem_union.mp hx with h | h
      · exact mb.le.trans (owner_unique g ha pr pb x h px)
      · exact owner_unique g' hb pr pm x h px
  choose! p hp using wit
  have inc : changes Q A B ⊆ A ∪ B := by
    intro m hm
    rcases mem_union.mp hm with h | h
    · exact mem_union_left _ (mem_sdiff.mp h).1
    · exact mem_union_right _ (mem_erase.mp (mem_sdiff.mp h).1).2
  refine ⟨p,?_,fun m hm => ⟨(hp m hm).1,(hp m hm).2.1,(hp m hm).2.2.1,(hp m hm).2.2.2.1⟩⟩
  intro x hx y hy eq
  apply le_antisymm
  · exact (hp x hx).2.2.2.2 y (inc hy) (by rw [eq]; exact (hp y hy).2.1)
  · exact (hp y hy).2.2.2.2 x (inc hx) (by rw [← eq]; exact (hp x hx).2.1)

/-- No multiplication by depth, number of bands or number of orientations.
The denominator is the age at Q+1 in both directions. -/
theorem change_prefix {Q X : ℕ} {A B D : Finset ℕ}
    (g : Greedy true Q A) (g' : Greedy true (Q+1) B) (even : 2 ∣ Q)
    (sub : D ⊆ changes Q A B) (cut : ∀ m ∈ D, Q+1-m ≤ 2*X+1) :
    2 * weight (Q+1) D ≤ pool Q (X+1) - 1 := by
  obtain ⟨p,inj,hp⟩ := change_labels g g' even
  unfold weight pool
  rw [mul_sum,add_sub_cancel_left]
  refine sum_le_sum_of_injOn p (fun x hx y hy h => inj (sub hx) (sub hy) h)
    ?_ ?_ (by intros; split <;> positivity)
  · intro r hr
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hr
    have := cut m hm
    have := (hp m (sub hm)).2.2.2
    exact mem_range.mpr (by omega)
  · intro m hm
    obtain ⟨pr,_,np,le⟩ := hp m (sub hm)
    have pos := pr.pos
    have age : 0 < Q+1-m := by omega
    rw [ite_eq_left ⟨pr,np⟩, ← mul_div_assoc, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast le

private theorem pool_mono (Q : ℕ) : Monotone (pool Q) := by
  intro i j le
  unfold pool
  refine add_le_add le_rfl ?_
  apply sum_le_sum_of_subset_of_nonneg (Finset.range_mono le)
  intro p _ _
  split <;> positivity

/-- An absolute bound for the combined weighted variation over all
scales. No primorial assumption or bound on either scan is needed. -/
theorem change_total {Q : ℕ} {A B : Finset ℕ}
    (g : Greedy true Q A) (g' : Greedy true (Q+1) B) (even : 2 ∣ Q) :
    (∑ m ∈ changes Q A B,
      (2:ℝ) / (((Q+1-m:ℕ):ℝ) * pool Q (Q+1-m)^2)) ≤ 1 - 1 / pool Q (Q+1) := by
  obtain ⟨p,inj,hp⟩ := change_labels g g' even
  calc
    _ ≤ ∑ r ∈ range (Q+1), fee Q r := by
      refine sum_le_sum_of_injOn p inj ?_ ?_ (fun r _ _ => fee_nonneg Q r)
      · intro r hr
        obtain ⟨m,hm,rfl⟩ := mem_image.mp hr
        have := (hp m hm).2.2.2
        have := (hp m hm).1.pos
        exact mem_range.mpr (by omega)
      · intro m hm
        obtain ⟨pr,_,np,le⟩ := hp m hm
        rw [fee_formula pr np]
        have pos := pr.pos
        have age : 0 < Q+1-m := by omega
        have u := pool_pos Q (p m)
        have v := pool_pos Q (p m+1)
        have w := pool_pos Q (Q+1-m)
        have h₁ := pool_mono Q (show p m ≤ Q+1-m by omega)
        have h₂ := pool_mono Q (show p m+1 ≤ Q+1-m by omega)
        have h₃ : 2 * (p m:ℝ) ≤ ((Q+1-m:ℕ):ℝ) := by exact_mod_cast le
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_two,
          ← mul_assoc, ← mul_assoc, ← mul_assoc]
        exact mul_le_mul (mul_le_mul h₃ h₁ u.le (by positivity)) h₂ v.le (by positivity)
    _ = _ := by
      unfold fee
      rw [sum_range_sub' (fun r => 1 / pool Q r)]
      simp [pool]

end Erdos460.CenterPair
#print axioms Erdos460.CenterPair.force
#print axioms Erdos460.CenterPair.common
#print axioms Erdos460.CenterPair.primorial_prefix
#print axioms Erdos460.CenterPair.primorial_mass
#print axioms Erdos460.CenterPair.joint_blocks
#print axioms Erdos460.CenterPair.paired_iff
#print axioms Erdos460.CenterPair.repeated_centers
#print axioms Erdos460.CenterPair.basic_delay
#print axioms Erdos460.CenterPair.release_delay
#print axioms Erdos460.CenterPair.retained
#print axioms Erdos460.CenterPair.direct_cost
#print axioms Erdos460.CenterPair.common_mass
#print axioms Erdos460.CenterPair.shift_credit
#print axioms Erdos460.CenterPair.successor_mass
#print axioms Erdos460.CenterPair.spent
#print axioms Erdos460.CenterPair.no_branch
#print axioms Erdos460.CenterPair.chain_charge
#print axioms Erdos460.CenterPair.both_charges
#print axioms Erdos460.CenterPair.global_transfer
#print axioms Erdos460.CenterPair.long_jumps
#print axioms Erdos460.CenterPair.shallow_cost
#print axioms Erdos460.CenterPair.deep_iff
#print axioms Erdos460.CenterPair.peel
#print axioms Erdos460.CenterPair.dense_rank
#print axioms Erdos460.CenterPair.simultaneous
#print axioms Erdos460.CenterPair.residual_power
#print axioms Erdos460.CenterPair.power_tail
#print axioms Erdos460.CenterPair.prime_budget
#print axioms Erdos460.CenterPair.discarded
#print axioms Erdos460.CenterPair.tight_prime
#print axioms Erdos460.CenterPair.tight_iff
#print axioms Erdos460.CenterPair.tight_simultaneous
#print axioms Erdos460.CenterPair.change_labels
#print axioms Erdos460.CenterPair.change_prefix
#print axioms Erdos460.CenterPair.change_total
