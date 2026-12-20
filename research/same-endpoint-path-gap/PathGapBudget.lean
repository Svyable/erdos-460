import Std

namespace Erdos460.PathGapBudget

structure Edge where
  owner : Nat
  target : Nat

def Edge.gap (e : Edge) : Nat := e.target - e.owner

inductive Path : Nat → Nat → Type
  | nil (a : Nat) : Path a a
  | cons {a b c : Nat} (increases : a < b) (tail : Path b c) : Path a c

def Path.edges {a b : Nat} : Path a b → List Edge
  | .nil _ => []
  | @Path.cons x y _ _ tail => ⟨x, y⟩ :: tail.edges

def span (es : List Edge) : Nat := (es.map Edge.gap).sum

theorem span_append (a b : List Edge) : span (a ++ b) = span a + span b := by
  simp [span, List.sum_append]

theorem path_span {a b : Nat} (p : Path a b) : a + span p.edges = b := by
  induction p with
  | nil => simp [Path.edges, span]
  | @cons x y z h tail ih =>
    change x + (y - x + span tail.edges) = z
    omega

structure BandPath (lo width : Nat) where
  first : Nat
  last : Nat
  first_ge : lo ≤ first
  last_le : last ≤ lo + width
  path : Path first last

def forestEdges {lo width : Nat} (ps : List (BandPath lo width)) : List Edge :=
  ps.flatMap (fun p => p.path.edges)

theorem forest_span {lo width : Nat} (ps : List (BandPath lo width)) :
    span (forestEdges ps) ≤ ps.length * width := by
  induction ps with
  | nil => simp [forestEdges, span]
  | cons p tail ih =>
    have hp := path_span p.path
    have ha := p.first_ge
    have hb := p.last_le
    have hs : span p.path.edges ≤ width := by omega
    change span (p.path.edges ++ forestEdges tail) ≤ (tail.length + 1) * width
    rw [span_append, Nat.add_mul, Nat.one_mul]
    omega

def short (H : Nat) (es : List Edge) : List Edge :=
  es.filter (fun e => e.gap ≤ 2 * H)

theorem long_cost (H : Nat) (es : List Edge)
    (even : ∀ e ∈ es, e.gap % 2 = 0) :
    (es.length - (short H es).length) * (2 * H + 2) ≤ span es := by
  induction es with
  | nil => simp [short, span]
  | cons e tail ih =>
    have ht := ih (fun a ha => even a (by simp [ha]))
    have he := even e (by simp)
    have hs : (short H tail).length ≤ tail.length := List.length_filter_le _ _
    change (_ - (short H (e :: tail)).length) * (2 * H + 2) ≤ e.gap + span tail
    by_cases hex : e.gap ≤ 2 * H
    · simpa [short, hex, Nat.succ_sub_succ_eq_sub] using
        Nat.le_trans ht (Nat.le_add_left (span tail) e.gap)
    · have hgap : 2 * H + 2 ≤ e.gap := by omega
      have hlen : (e :: tail).length - (short H (e :: tail)).length =
          (tail.length - (short H tail).length) + 1 := by
        simp only [short, List.filter_cons, decide_eq_true_eq, hex, ite_false,
          List.length_cons]
        exact Nat.succ_sub hs
      rw [hlen, Nat.add_mul, Nat.one_mul]
      omega

def guaranteed (H width : Nat) (paths : Nat) (edges : Nat) : Nat :=
  edges - paths * width / (2 * H + 2)

theorem guaranteed_short {lo width H : Nat} (ps : List (BandPath lo width))
    (even : ∀ e ∈ forestEdges ps, e.gap % 2 = 0) :
    guaranteed H width ps.length (forestEdges ps).length ≤
      (short H (forestEdges ps)).length := by
  have hl := Nat.le_trans (long_cost H (forestEdges ps) even) (forest_span ps)
  have hd := (Nat.le_div_iff_mul_le (by omega)).2 hl
  unfold guaranteed
  omega

theorem gap_dvd {n a b : Nat} (hab : a ≤ b) (hbn : b ≤ n) (h : a ∣ n - b) :
    a ∣ n - (b - a) := by
  have hh : n - (b - a) = a + (n - b) := by omega
  rw [hh]
  exact Nat.dvd_add (Nat.dvd_refl a) h

def parityBudget (n H : Nat) : Nat :=
  ((List.range H).map (fun i => n - 2 * (i+1))).prod

theorem member_dvd_prod (l : List Nat) (x : Nat) (hx : x ∈ l) : x ∣ l.prod := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst a
      exact Nat.dvd_mul_right x l.prod
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left l.prod a)

theorem short_owner_dvd {n H : Nat} {e : Edge}
    (ha : e.owner < e.target) (hb : e.target ≤ n) (hd : e.owner ∣ n - e.target)
    (he : e.gap % 2 = 0) (hs : e.gap ≤ 2 * H) :
    e.owner ∣ parityBudget n H := by
  have hpos : 0 < e.gap := by unfold Edge.gap; omega
  let i := e.gap / 2 - 1
  have hi : i < H := by dsimp [i]; omega
  have hh : 2 * (i+1) = e.gap := by dsimp [i]; omega
  apply Nat.dvd_trans (gap_dvd (Nat.le_of_lt ha) hb hd)
  change n - e.gap ∣ parityBudget n H
  rw [← hh]
  exact member_dvd_prod _ _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem coprime_prod (a : Nat) (l : List Nat)
    (h : ∀ b ∈ l, a.Coprime b) : a.Coprime l.prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    exact Nat.Coprime.mul_right (h b (by simp)) (ih (fun c hc => h c (by simp [hc])))

theorem prod_dvd_of_pairwise (l : List Nat) (z : Nat)
    (hc : l.Pairwise Nat.Coprime) (hd : ∀ a ∈ l, a ∣ z) : l.prod ∣ z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases List.pairwise_cons.mp hc with ⟨hhead, htail⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_prod a l hhead)
      (hd a (by simp)) (ih htail (fun b hb => hd b (by simp [hb])))

theorem short_packet_dvd {n H : Nat} (es : List Edge)
    (h : ∀ e ∈ es, e.owner < e.target ∧ e.target ≤ n ∧
      e.owner ∣ n - e.target ∧ e.gap % 2 = 0)
    (hc : ((short H es).map Edge.owner).Pairwise Nat.Coprime) :
    ((short H es).map Edge.owner).prod ∣ parityBudget n H := by
  apply prod_dvd_of_pairwise _ _ hc
  intro a ha
  rcases List.mem_map.mp ha with ⟨e, hm, rfl⟩
  have he := List.mem_filter.mp hm
  rcases h e he.1 with ⟨ha, hb, hd, hv⟩
  exact short_owner_dvd ha hb hd hv (of_decide_eq_true he.2)

theorem path_owner_ge {a b : Nat} (p : Path a b) (e : Edge) (he : e ∈ p.edges) :
    a ≤ e.owner := by
  induction p with
  | nil => simp [Path.edges] at he
  | @cons x y z h tail ih =>
    rcases List.mem_cons.mp he with he | he
    · subst e
      exact Nat.le_refl x
    · have hh := ih he
      omega

theorem forest_owner_ge {lo width : Nat} (ps : List (BandPath lo width)) (e : Edge)
    (he : e ∈ forestEdges ps) : lo ≤ e.owner := by
  rcases List.mem_flatMap.mp he with ⟨p, _, hp⟩
  exact Nat.le_trans p.first_ge (path_owner_ge p.path e hp)

theorem pow_length_le_prod (k : Nat) (l : List Nat) (h : ∀ a ∈ l, k ≤ a) :
    k ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change k ^ (l.length + 1) ≤ a * l.prod
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

structure Band where
  lo : Nat
  width : Nat
  paths : List (BandPath lo width)
  lo_pos : 0 < lo

def packetEdges (bs : List Band) : List Edge :=
  bs.flatMap (fun b => forestEdges b.paths)

def lower (H : Nat) (bs : List Band) : Nat :=
  (bs.map (fun b => b.lo ^ guaranteed H b.width b.paths.length
    (forestEdges b.paths).length)).prod

theorem lower_le (H : Nat) (bs : List Band)
    (he : ∀ e ∈ packetEdges bs, e.gap % 2 = 0) :
    lower H bs ≤ ((short H (packetEdges bs)).map Edge.owner).prod := by
  induction bs with
  | nil => simp [lower, short, packetEdges]
  | cons b bs ih =>
    let es := forestEdges b.paths
    let rest := packetEdges bs
    have hb : ∀ e ∈ es, e.gap % 2 = 0 := fun e h =>
      he e (List.mem_append_left rest h)
    have hr : ∀ e ∈ rest, e.gap % 2 = 0 := fun e h =>
      he e (List.mem_append_right es h)
    have hg := guaranteed_short (H := H) b.paths hb
    have hp := Nat.pow_le_pow_right b.lo_pos hg
    have hh : b.lo ^ (short H es).length ≤ ((short H es).map Edge.owner).prod := by
      refine (List.length_map (f := Edge.owner)).symm ▸ pow_length_le_prod _ _ ?_
      intro a ha
      rcases List.mem_map.mp ha with ⟨e, h, rfl⟩
      exact forest_owner_ge b.paths e (List.mem_filter.mp h).1
    change b.lo ^ _ * lower H bs ≤ ((short H (es ++ rest)).map Edge.owner).prod
    simp only [short, List.filter_append, List.map_append, List.prod_append]
    exact Nat.mul_le_mul (Nat.le_trans hp hh) (ih hr)

theorem prod_pos (xs : List Nat) (h : ∀ x ∈ xs, 0 < x) : 0 < xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.mul_pos (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem parityBudget_pos {n H : Nat} (hn : 2 * H < n) : 0 < parityBudget n H := by
  apply prod_pos
  intro x h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have hi' := List.mem_range.mp hi
  omega

/-- Different bands spend one common parity budget, not a fresh budget per band. -/
theorem same_endpoint_bound {n H : Nat} (bs : List Band)
    (hn : 2 * H < n)
    (h : ∀ e ∈ packetEdges bs, e.owner < e.target ∧ e.target ≤ n ∧
      e.owner ∣ n - e.target ∧ e.gap % 2 = 0)
    (hc : ((short H (packetEdges bs)).map Edge.owner).Pairwise Nat.Coprime) :
    lower H bs ≤ parityBudget n H := by
  exact Nat.le_trans (lower_le H bs (fun e he => (h e he).2.2.2))
    (Nat.le_of_dvd (parityBudget_pos hn) (short_packet_dvd _ h hc))

example : (short 1 [⟨3, 5⟩, ⟨3, 7⟩]).length = 1 := by decide +kernel
example : ¬ ([3, 3] : List Nat).Pairwise Nat.Coprime := by decide +kernel

#print axioms same_endpoint_bound

#print axioms path_span
#print axioms forest_span
#print axioms long_cost
#print axioms guaranteed_short
#print axioms short_packet_dvd

end Erdos460.PathGapBudget

