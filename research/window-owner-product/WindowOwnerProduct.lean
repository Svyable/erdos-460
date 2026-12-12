import AcquisitionFixedPoint

set_option autoImplicit false
set_option warningAsError true
namespace Erdos460.Acquisition

/-- A positive chronological blocker larger than the reserved cutoff. -/
def WindowBlocker (n Y : Nat) (tau : Nat → Nat) (d r : Nat) : Prop :=
  Prime r ∧ Y < r ∧ r ∣ n-d ∧ 0 < tau r ∧ tau r < d ∧ r ∣ d-tau r

theorem window_blocker_exists {n Y d p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hd : d < n) (hp : Prime p) (hpd : p ∣ n-d)
    (ht : d < tau p) (he : Nat.Coprime (n-d) n)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n) :
    ∃ r, WindowBlocker n Y tau d r := by
  obtain ⟨r,hr,_,hrd,hrt,_⟩ := delayed_gap h hd hp hpd ht
  have hn : ¬ r ∣ n := fun hdiv =>
    Nat.not_coprime_of_dvd_of_dvd hr.1 hrd hdiv he
  have hlarge : Y < r := by
    by_cases hle : r ≤ Y
    · exact False.elim (hn (hw r hr hle))
    · omega
  have hrmark := h.incidence r hr (by omega)
  have hpos : 0 < tau r := by
    by_cases hz : tau r = 0
    · rw [hz, Nat.sub_zero] at hrmark
      exact False.elim (hn hrmark)
    · omega
  have hgap := Nat.dvd_sub hrmark hrd
  rw [show n-tau r-(n-d)=d-tau r by omega] at hgap
  exact ⟨r,hr,hlarge,hrd,hpos,hrt,hgap⟩

theorem window_distinct_prime_coprime {r s : Nat}
    (hr : Prime r) (hs : Prime s) (hne : r ≠ s) : Nat.Coprime r s := by
  change Nat.gcd r s = 1
  rcases hr.2 _ (Nat.gcd_dvd_left r s) with h1 | h2
  · exact h1
  · have hrs : r ∣ s := h2 ▸ Nat.gcd_dvd_right r s
    rcases hs.2 r hrs with h1 | h2
    · have := hr.1
      omega
    · exact False.elim (hne h2)

/-- All eligible delayed rows in a short window admit simultaneous
witnesses. Different rows have coprime blocker labels, not necessarily
different owner offsets. -/
theorem window_blocker_map {n Y L : Nat} {tau p : Nat → Nat}
    (h : Ledger n tau) (rows : List Nat) (hs : rows.Pairwise (· < ·))
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hr : ∀ d ∈ rows, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Prime (p d) ∧ p d ∣ n-d ∧ d < tau (p d) ∧ Nat.Coprime (n-d) n) :
    ∃ r : Nat → Nat, (∀ d ∈ rows, WindowBlocker n Y tau d (r d)) ∧
      rows.Pairwise (fun d e => Nat.Coprime (r d) (r e)) := by
  classical
  have hex : ∀ d, d ∈ rows → ∃ r, WindowBlocker n Y tau d r := by
    intro d hd
    obtain ⟨_,_,hdn,hp,hpd,ht,he⟩ := hr d hd
    exact window_blocker_exists h hdn hp hpd ht he hw
  let r : Nat → Nat := fun d => if hd : d ∈ rows then Classical.choose (hex d hd) else 1
  have hb : ∀ d ∈ rows, WindowBlocker n Y tau d (r d) := by
    intro d hd
    simpa [r,hd] using Classical.choose_spec (hex d hd)
  refine ⟨r,hb,hs.imp_of_mem ?_⟩
  intro d e hd he hde
  obtain ⟨hp,hY,hdiv,_,_,_⟩ := hb d hd
  obtain ⟨hq,_,hdiv',_,_,_⟩ := hb e he
  apply window_distinct_prime_coprime hp hq
  intro heq
  rw [← heq] at hdiv'
  have hg := Nat.dvd_sub hdiv hdiv'
  have hdn := (hr d hd).2.2.1
  have hen := (hr e he).2.2.1
  rw [show n-d-(n-e)=e-d by omega] at hg
  have hle := Nat.le_of_dvd (by omega : 0 < e-d) hg
  have hlo := (hr d hd).1
  have hhi := (hr e he).2.1
  omega

private theorem member_dvd_product {r : Nat} {xs : List Nat} (h : r ∈ xs) :
    r ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.mem_cons] at h
    rw [List.prod_cons]
    rcases h with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

private theorem coprime_product {r : Nat} (xs : List Nat)
    (h : ∀ q ∈ xs, Nat.Coprime r q) : Nat.Coprime r xs.prod := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons]
    exact (h q (by simp)).mul_right (ih (fun s hs => h s (List.mem_cons_of_mem q hs)))

private theorem product_dvd_of_coprime {m : Nat} (xs : List Nat)
    (hc : xs.Pairwise Nat.Coprime) (hd : ∀ p ∈ xs, p ∣ m) :
    xs.prod ∣ m := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons]
    rw [List.pairwise_cons] at hc
    exact (coprime_product ps hc.1).mul_dvd_of_dvd_of_dvd
      (hd p (by simp)) (ih hc.2 (fun q hq => hd q (List.mem_cons_of_mem p hq)))

private theorem power_le_product (Y : Nat) (xs : List Nat)
    (h : ∀ p ∈ xs, Y ≤ p) : Y ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, Nat.pow_succ, List.prod_cons, Nat.mul_comm p]
    exact Nat.mul_le_mul (ih (fun q hq => h q (List.mem_cons_of_mem p hq))) (h p (by simp))

/-- Owner fibre: a single earlier owner has to pay a distinct prime
for each assigned close row. Its available product divides not merely
its mark, but the gcd with the product of all later row gaps.
This is a sharper, witness-independent owner capacity. -/
theorem window_owner_gcd_capacity {n Y a : Nat} {tau r : Nat → Nat}
    (h : Ledger n tau) (ha : a < n) (rows : List Nat)
    (hb : ∀ d ∈ rows, WindowBlocker n Y tau d (r d))
    (hc : rows.Pairwise (fun d e => Nat.Coprime (r d) (r e))) :
    let fibre := rows.filter (fun d => tau (r d) == a)
    let gaps := (rows.filter (fun d => a < d)).map (fun d => d-a)
    let labels := fibre.map r
    labels.prod ∣ Nat.gcd (n-a) gaps.prod ∧
      (Y+1)^fibre.length ≤ Nat.gcd (n-a) gaps.prod := by
  dsimp only
  let fibre := rows.filter (fun d => tau (r d) == a)
  let gaps := (rows.filter (fun d => a < d)).map (fun d => d-a)
  let labels := fibre.map r
  change labels.prod ∣ Nat.gcd (n-a) gaps.prod ∧
      (Y+1)^fibre.length ≤ Nat.gcd (n-a) gaps.prod
  have hcop : labels.Pairwise Nat.Coprime :=
    (hc.filter _).map r (fun _ _ h => h)
  have hprops : ∀ q ∈ labels, Prime q ∧ Y < q ∧ q ∣ n-a ∧ q ∣ gaps.prod := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hdr,heq⟩ := List.mem_filter.mp hd
    have he : tau (r d) = a := by simpa using heq
    obtain ⟨hp,hY,_,_,hlt,hgap⟩ := hb d hdr
    have hmark := h.incidence (r d) hp (by omega)
    rw [he] at hmark hlt hgap
    have hmem : d-a ∈ gaps := List.mem_map.mpr
      ⟨d,List.mem_filter.mpr ⟨hdr,by simpa using hlt⟩,rfl⟩
    exact ⟨hp,hY,hmark,Nat.dvd_trans hgap (member_dvd_product hmem)⟩
  have hdiv := product_dvd_of_coprime labels hcop (fun q hq =>
    Nat.dvd_gcd (hprops q hq).2.2.1 (hprops q hq).2.2.2)
  refine ⟨hdiv,?_⟩
  have hp := power_le_product (Y+1) labels (fun q hq => by
    have := (hprops q hq).2.1
    omega)
  have he : labels.length = fibre.length := List.length_map r
  rw [he] at hp
  exact Nat.le_trans hp (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hdiv)

/-- The arithmetic ceiling of one earlier owner, using every future row
in the window, independently of which blocker witnesses are selected. -/
def windowOwnerGcd (n : Nat) (rows : List Nat) (a : Nat) : Nat :=
  Nat.gcd (n-a) ((rows.filter (fun d => a < d)).map (fun d => d-a)).prod

private theorem product_positive (xs : List Nat) (h : ∀ q ∈ xs, 0 < q) :
    0 < xs.prod := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h q (by simp)) (ih (fun p hp => h p (List.mem_cons_of_mem q hp)))

/-- Global product capacity: all close eligible delayed rows must fit in
the gcd budgets of their actual earlier owners. No distinct-owner
hypothesis and no selection of one canonical blocker per owner is needed. -/
theorem window_global_gcd_capacity {n Y L : Nat} {tau p : Nat → Nat}
    (h : Ledger n tau) (rows owners : List Nat)
    (hs : rows.Pairwise (· < ·))
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hr : ∀ d ∈ rows, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Prime (p d) ∧ p d ∣ n-d ∧ d < tau (p d) ∧ Nat.Coprime (n-d) n)
    (ha : ∀ a ∈ owners, a < n)
    (hcover : ∀ q, Prime q → 0 < tau q → tau q < L+Y → tau q ∈ owners) :
    (Y+1)^rows.length ≤ (owners.map (windowOwnerGcd n rows)).prod := by
  obtain ⟨r,hb,hc⟩ := window_blocker_map h rows hs hw hr
  let caps := owners.map (windowOwnerGcd n rows)
  have hcop : (rows.map r).Pairwise Nat.Coprime := hc.map r (fun _ _ h => h)
  have hdiv : ∀ q ∈ rows.map r, q ∣ caps.prod := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hp,_,_,hpos,hlt,hgap⟩ := hb d hd
    have hu := (hr d hd).2.1
    have hown := hcover (r d) hp hpos (by omega)
    have hmark := h.incidence (r d) hp (by have := (hr d hd).2.2.1; omega)
    have hmem : d-tau (r d) ∈
        (rows.filter (fun e => tau (r d) < e)).map (fun e => e-tau (r d)) :=
      List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,by simpa using hlt⟩,rfl⟩
    have hcap : r d ∣ windowOwnerGcd n rows (tau (r d)) :=
      Nat.dvd_gcd hmark (Nat.dvd_trans hgap (member_dvd_product hmem))
    have hcapmem : windowOwnerGcd n rows (tau (r d)) ∈ caps :=
      List.mem_map.mpr ⟨tau (r d),hown,rfl⟩
    exact Nat.dvd_trans hcap (member_dvd_product hcapmem)
  have hprod := product_dvd_of_coprime (rows.map r) hcop hdiv
  have hpos : 0 < caps.prod := product_positive caps (by
    intro c hc
    obtain ⟨a,ham,rfl⟩ := List.mem_map.mp hc
    exact Nat.gcd_pos_of_pos_left _ (by have := ha a ham; omega))
  have hpow := power_le_product (Y+1) (rows.map r) (by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    have := (hb d hd).2.1
    omega)
  rw [List.length_map] at hpow
  exact Nat.le_trans hpow (Nat.le_of_dvd hpos hprod)

/-- A capacity deficit rules out simultaneous delay: some prime is
acquired by its candidate row. This is a finite forcing certificate,
not an asymptotic supply or selected-weight lower bound. -/
theorem window_capacity_forces_timely {n Y L : Nat} {tau p : Nat → Nat}
    (h : Ledger n tau) (rows owners : List Nat)
    (hs : rows.Pairwise (· < ·))
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hr : ∀ d ∈ rows, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Prime (p d) ∧ p d ∣ n-d ∧ Nat.Coprime (n-d) n)
    (ha : ∀ a ∈ owners, a < n)
    (hcover : ∀ q, Prime q → 0 < tau q → tau q < L+Y → tau q ∈ owners)
    (hdef : (owners.map (windowOwnerGcd n rows)).prod < (Y+1)^rows.length) :
    ∃ d ∈ rows, tau (p d) ≤ d := by
  classical
  apply Classical.byContradiction
  intro hex
  have hd : ∀ d ∈ rows, d < tau (p d) := by
    intro d hm
    apply Classical.byContradiction
    intro hbad
    exact hex ⟨d,hm,by omega⟩
  have hall : ∀ d ∈ rows, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Prime (p d) ∧ p d ∣ n-d ∧ d < tau (p d) ∧ Nat.Coprime (n-d) n := by
    intro d hm
    obtain ⟨hL,hU,hn,hp,hdiv,he⟩ := hr d hm
    exact ⟨hL,hU,hn,hp,hdiv,hd d hm,he⟩
  have hc := window_global_gcd_capacity h rows owners hs hw hall ha hcover
  omega

/-- Prefix-only forcing. To exclude an entirely empty future window,
only the earlier owner list is needed. Each candidate must carry an
anchor-eligible prime not acquired before the window. A deficit in the
prefix gcd capacity forces a genuinely fresh offset in that window. -/
theorem prefix_capacity_forces_fresh {n Y L : Nat} {tau p : Nat → Nat}
    (h : Ledger n tau) (rows owners : List Nat)
    (hs : rows.Pairwise (· < ·)) (horizon : L+Y < n)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hr : ∀ d ∈ rows, L ≤ d ∧ d ≤ L+Y ∧
      Prime (p d) ∧ p d ∣ n-d ∧ L ≤ tau (p d) ∧ Nat.Coprime (n-d) n)
    (ha : ∀ a ∈ owners, a < L)
    (hprefix : ∀ q, Prime q → 0 < tau q → tau q < L → tau q ∈ owners)
    (hdef : (owners.map (windowOwnerGcd n rows)).prod < (Y+1)^rows.length) :
    ∃ a, L ≤ a ∧ a ≤ L+Y ∧ Fresh n tau a := by
  classical
  apply Classical.byContradiction
  intro hempty
  have hsch := ledger_to_schedule h
  have hexclude : ∀ q, Prime q → tau q ≤ L+Y → tau q < L := by
    intro q hq hqbound
    apply Classical.byContradiction
    intro hn
    have hqfresh := ((hsch.owns q hq _ (by omega)).mp rfl).1
    exact hempty ⟨tau q,by omega,hqbound,hqfresh⟩
  have hall : ∀ d ∈ rows, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Prime (p d) ∧ p d ∣ n-d ∧ d < tau (p d) ∧ Nat.Coprime (n-d) n := by
    intro d hd
    obtain ⟨hlo,hhi,hp,hpd,ht,he⟩ := hr d hd
    have hdelay : d < tau (p d) := by
      apply Classical.byContradiction
      intro hbad
      have hh := hexclude (p d) hp (by omega)
      omega
    exact ⟨hlo,hhi,by omega,hp,hpd,hdelay,he⟩
  have hc := window_global_gcd_capacity h rows owners hs hw hall
    (fun a hm => by have := ha a hm; omega)
    (fun q hq hpos hlt => hprefix q hq hpos (hexclude q hq (by omega)))
  omega

/-- In a wheel-width interval the anchor-eligible marks cannot conflict
with each other. Their selection is determined by the owner prefix alone. -/
theorem short_window_fresh_iff_prefix {n Y L d : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hlo : L ≤ d) (hhi : d ≤ L+Y) (hd : d < n)
    (he : Nat.Coprime (n-d) n)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n) :
    Fresh n tau d ↔ ∀ q, Prime q → q ∣ n-d → L ≤ tau q := by
  constructor
  · intro hf q hq hqd
    exact Nat.le_trans hlo (hf.2 q hq hqd)
  · intro hpfx
    refine ⟨hd,?_⟩
    intro q hq hqd
    apply Classical.byContradiction
    intro hbad
    have hlow := hpfx q hq hqd
    have hn : ¬ q ∣ n := fun hdiv =>
      Nat.not_coprime_of_dvd_of_dvd hq.1 hqd hdiv he
    have hlarge : Y < q := by
      by_cases hle : q ≤ Y
      · exact False.elim (hn (hw q hq hle))
      · omega
    have ho := h.incidence q hq (by omega)
    have hg := Nat.dvd_sub ho hqd
    rw [show n-tau q-(n-d)=d-tau q by omega] at hg
    have hle := Nat.le_of_dvd (by omega : 0 < d-tau q) hg
    omega

/-- Every rejected eligible row in a short window has a positive
blocker strictly before the window; intra-window blocking is impossible. -/
theorem short_window_rejected_blocker {n Y L d : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hlo : L ≤ d) (hhi : d ≤ L+Y) (hd : d < n)
    (he : Nat.Coprime (n-d) n)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hbad : ¬ Fresh n tau d) :
    ∃ r, WindowBlocker n Y tau d r ∧ tau r < L := by
  classical
  have hex : ∃ r, Prime r ∧ r ∣ n-d ∧ tau r < L := by
    apply Classical.byContradiction
    intro hn
    apply hbad
    apply (short_window_fresh_iff_prefix h hlo hhi hd he hw).mpr
    intro q hq hqd
    apply Classical.byContradiction
    intro hlt
    exact hn ⟨q,hq,hqd,by omega⟩
  obtain ⟨r,hr,hrd,hrt⟩ := hex
  have hn : ¬ r ∣ n := fun hdiv =>
    Nat.not_coprime_of_dvd_of_dvd hr.1 hrd hdiv he
  have hlarge : Y < r := by
    by_cases hle : r ≤ Y
    · exact False.elim (hn (hw r hr hle))
    · omega
  have hmark := h.incidence r hr (by omega)
  have hpos : 0 < tau r := by
    by_cases hz : tau r = 0
    · rw [hz,Nat.sub_zero] at hmark
      exact False.elim (hn hmark)
    · omega
  have hgap := Nat.dvd_sub hmark hrd
  rw [show n-tau r-(n-d)=d-tau r by omega] at hgap
  exact ⟨r,⟨hr,hlarge,hrd,hpos,by omega,hgap⟩,hrt⟩

/-- Quantitative prefix capacity for ANY rejected sublist, including
rows with no unacquired prime. The ceiling is computed on the entire
eligible row set, not on the unknown rejected sublist. -/
theorem prefix_rejected_product_bound {n Y L : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rows rejected owners : List Nat)
    (hs : rejected.Pairwise (· < ·)) (hsub : ∀ d ∈ rejected, d ∈ rows)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hr : ∀ d ∈ rejected, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Nat.Coprime (n-d) n ∧ ¬ Fresh n tau d)
    (ha : ∀ a ∈ owners, a < n)
    (hprefix : ∀ q, Prime q → 0 < tau q → tau q < L → tau q ∈ owners) :
    (Y+1)^rejected.length ≤ (owners.map (windowOwnerGcd n rows)).prod := by
  classical
  have hex : ∀ d, d ∈ rejected → ∃ r, WindowBlocker n Y tau d r ∧ tau r < L := by
    intro d hd
    obtain ⟨hlo,hhi,hn,he,hbad⟩ := hr d hd
    exact short_window_rejected_blocker h hlo hhi hn he hw hbad
  let r : Nat → Nat := fun d => if hd : d ∈ rejected then Classical.choose (hex d hd) else 1
  have hb : ∀ d ∈ rejected, WindowBlocker n Y tau d (r d) ∧ tau (r d) < L := by
    intro d hd
    simpa [r,hd] using Classical.choose_spec (hex d hd)
  have hpairs : rejected.Pairwise (fun d e => Nat.Coprime (r d) (r e)) := by
    apply hs.imp_of_mem
    intro d e hd he hde
    obtain ⟨hp,hY,hdiv,_,_,_⟩ := (hb d hd).1
    obtain ⟨hq,_,hdiv',_,_,_⟩ := (hb e he).1
    apply window_distinct_prime_coprime hp hq
    intro heq
    rw [← heq] at hdiv'
    have hg := Nat.dvd_sub hdiv hdiv'
    have hdn := (hr d hd).2.2.1
    have hen := (hr e he).2.2.1
    rw [show n-d-(n-e)=e-d by omega] at hg
    have hle := Nat.le_of_dvd (by omega : 0 < e-d) hg
    have hlo := (hr d hd).1
    have hhi := (hr e he).2.1
    omega
  let caps := owners.map (windowOwnerGcd n rows)
  have hcop : (rejected.map r).Pairwise Nat.Coprime := hpairs.map r (fun _ _ h => h)
  have hdiv : ∀ q ∈ rejected.map r, q ∣ caps.prod := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hp,_,_,hpos,hlt,hgap⟩ := (hb d hd).1
    have hown := hprefix (r d) hp hpos (hb d hd).2
    have hmark := h.incidence (r d) hp (by have := (hr d hd).2.2.1; omega)
    have hmem : d-tau (r d) ∈
        (rows.filter (fun e => tau (r d) < e)).map (fun e => e-tau (r d)) :=
      List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hsub d hd,by simpa using hlt⟩,rfl⟩
    have hcap : r d ∣ windowOwnerGcd n rows (tau (r d)) :=
      Nat.dvd_gcd hmark (Nat.dvd_trans hgap (member_dvd_product hmem))
    exact Nat.dvd_trans hcap (member_dvd_product (List.mem_map.mpr ⟨tau (r d),hown,rfl⟩))
  have hprod := product_dvd_of_coprime (rejected.map r) hcop hdiv
  have hpos : 0 < caps.prod := product_positive caps (by
    intro c hc
    obtain ⟨a,ham,rfl⟩ := List.mem_map.mp hc
    exact Nat.gcd_pos_of_pos_left _ (by have := ha a ham; omega))
  have hpow := power_le_product (Y+1) (rejected.map r) (by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    have := (hb d hd).1.2.1
    omega)
  rw [List.length_map] at hpow
  exact Nat.le_trans hpow (Nat.le_of_dvd hpos hprod)

/-- Direct cardinality form: a finite prefix capacity below the next
power excludes more than K rejected rows in the short window. -/
theorem prefix_rejected_count_le {n Y L K : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rows rejected owners : List Nat)
    (hs : rejected.Pairwise (· < ·)) (hsub : ∀ d ∈ rejected, d ∈ rows)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hr : ∀ d ∈ rejected, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Nat.Coprime (n-d) n ∧ ¬ Fresh n tau d)
    (ha : ∀ a ∈ owners, a < n)
    (hprefix : ∀ q, Prime q → 0 < tau q → tau q < L → tau q ∈ owners)
    (hcap : (owners.map (windowOwnerGcd n rows)).prod < (Y+1)^(K+1)) :
    rejected.length ≤ K := by
  have hbound := prefix_rejected_product_bound h rows rejected owners hs hsub hw hr ha hprefix
  apply Classical.byContradiction
  intro hbad
  have hpow := Nat.pow_le_pow_right (by omega : 0 < Y+1)
    (by omega : K+1 ≤ rejected.length)
  omega

open Classical in
noncomputable def freshFlag (n : Nat) (tau : Nat → Nat) (d : Nat) : Bool :=
  decide (Fresh n tau d)

private theorem filter_partition_length (f : Nat → Bool) (rows : List Nat) :
    (rows.filter f).length + (rows.filter (fun d => !f d)).length = rows.length := by
  induction rows with
  | nil => simp
  | cons d ds ih =>
    cases hf : f d <;> simp [hf] <;> omega

/-- Quantitative selection floor on an entire eligible short window.
The prefix alone supplies the capacity; at most K rows can be rejected
if that capacity is below the (K+1)-st power of the cutoff plus one. -/
theorem prefix_selected_count_lower {n Y L K : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rows owners : List Nat)
    (hs : rows.Pairwise (· < ·))
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hr : ∀ d ∈ rows, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧ Nat.Coprime (n-d) n)
    (ha : ∀ a ∈ owners, a < n)
    (hprefix : ∀ q, Prime q → 0 < tau q → tau q < L → tau q ∈ owners)
    (hcap : (owners.map (windowOwnerGcd n rows)).prod < (Y+1)^(K+1)) :
    rows.length-K ≤ (rows.filter (freshFlag n tau)).length := by
  classical
  let rejected := rows.filter (fun d => !freshFlag n tau d)
  have hsub : ∀ d ∈ rejected, d ∈ rows := fun d hd => (List.mem_filter.mp hd).1
  have hbad : ∀ d ∈ rejected, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Nat.Coprime (n-d) n ∧ ¬ Fresh n tau d := by
    intro d hd
    obtain ⟨hlo,hhi,hn,he⟩ := hr d (hsub d hd)
    refine ⟨hlo,hhi,hn,he,?_⟩
    have hf := (List.mem_filter.mp hd).2
    simpa [freshFlag] using hf
  have hc := prefix_rejected_count_le h rows rejected owners
    (hs.filter _) hsub hw hbad ha hprefix hcap
  have hsum := filter_partition_length (freshFlag n tau) rows
  change (rows.filter (freshFlag n tau)).length + rejected.length = rows.length at hsum
  omega

#print axioms prefix_selected_count_lower

#print axioms short_window_fresh_iff_prefix
#print axioms short_window_rejected_blocker
#print axioms prefix_rejected_product_bound
#print axioms prefix_rejected_count_le

#print axioms prefix_capacity_forces_fresh
#print axioms window_global_gcd_capacity
#print axioms window_capacity_forces_timely

#print axioms window_blocker_exists
#print axioms window_distinct_prime_coprime
#print axioms window_blocker_map
#print axioms window_owner_gcd_capacity

end Erdos460.Acquisition
