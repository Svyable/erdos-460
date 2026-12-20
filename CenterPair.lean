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
