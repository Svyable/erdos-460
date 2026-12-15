/- Erdős 460 — novel finite core NOT in EscapeFormal.lean:
   CRT rough/proper prescription on the first window.

   EscapeFormal.lean certifies the primorial prefix, first escape,
   shift, dyadic shells and charging.  It does NOT certify:
   (1) the exact first-window selection through `2q` (Escape.md:
       for even `n` with least omitted prime `q`, survivors through
       `2q` are exactly `1` and the primes in `[q,2q]` not dividing
       `n`);
   (2) the proper/rough criterion for a window prime in terms of
       earlier window primes;
   (3) abstract CRT for pairwise-coprime moduli (core-only, by a
       pigeonhole argument — no Bezout, no Mathlib);
   (4) mask realizability: for fixed odd prime `q` and EVERY
       prescribed subset `T` of the window primes `> q`, infinitely
       many `n` have the same first-window selection (all window
       primes selected) with precisely the `T`-primes proper and the
       rest rough.  Hence no positive fraction of the window weight
       beyond offset `1` is necessarily rough.

   Core-only Lean 4.36.0: no imports.  Standalone file, compiled
   outside any repo clone.  This does NOT resolve Erdős 460, does
   not control any later window, and claims no priority: the written
   argument is Escape.md's; what is new here is only its Lean
   certification.  See README.md for exact scope. -/

namespace Erdos460NovelCore

/-! ## Prime, greedy (anchored), rough/proper — minimal copies

    Definitions match EscapeFormal.lean (`Prime`, anchored greedy in
    offset coordinates, `RoughMark`/`ProperMark`); restated so this
    file is standalone. -/

def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem Prime.two_le {p : Nat} (hp : Prime p) : 2 ≤ p := hp.1

theorem exists_prime_dvd : ∀ m : Nat, 2 ≤ m → ∃ p, Prime p ∧ p ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm
    by_cases hp : Prime m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have hex : ∃ d : Nat, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hcon
        apply hp
        refine ⟨hm, fun d hd => ?_⟩
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = m
          · exact Or.inr h2
          · exact absurd ⟨d, hd, h1, h2⟩ hcon
      obtain ⟨d, hdvd, hd1, hdm⟩ := hex
      have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · rw [h] at hdvd; simp at hdvd; omega
        · exact h
      have hdlt : d < m := by
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      obtain ⟨p, hpp, hpd⟩ := ih d hdlt (by omega)
      exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩

theorem coprime_of_forall_prime {x y : Nat} (hx : x ≠ 0)
    (h : ∀ p : Nat, Prime p → p ∣ x → p ∣ y → False) :
    Nat.Coprime x y := by
  apply Classical.byContradiction
  intro hcop
  have hgcd_pos : 0 < Nat.gcd x y := by
    rcases Nat.eq_zero_or_pos (Nat.gcd x y) with h0 | h0
    · exfalso; apply hx
      have := Nat.gcd_dvd_left x y
      rw [h0] at this
      exact Nat.eq_zero_of_zero_dvd this
    · exact h0
  have hgcd2 : 2 ≤ Nat.gcd x y := by
    by_cases h1 : Nat.gcd x y = 1
    · exact absurd h1 hcop
    · omega
  obtain ⟨p, hp, hpd⟩ := exists_prime_dvd (Nat.gcd x y) hgcd2
  exact h p hp (Nat.dvd_trans hpd (Nat.gcd_dvd_left x y))
    (Nat.dvd_trans hpd (Nat.gcd_dvd_right x y))

/-- Anchored greedy selection in offset coordinates: `sel a = true`
    iff `1 ≤ a < n`, mark `n - a` coprime to `n` (the anchor, offset
    `0`) and to every earlier selected mark. -/
def GreedyB (n : Nat) (sel : Nat → Bool) : Prop :=
  ∀ a : Nat, sel a = true ↔
    1 ≤ a ∧ a < n ∧ Nat.Coprime (n - a) n ∧
      ∀ c : Nat, c < a → sel c = true → Nat.Coprime (n - a) (n - c)

def RoughMark (n a : Nat) : Prop :=
  n - a = 1 ∨ ∀ p : Nat, Prime p → p ∣ (n - a) → a < p

def ProperMark (n a : Nat) : Prop :=
  ∃ p : Nat, Prime p ∧ p ∣ (n - a) ∧ p ≤ a

theorem not_rough_and_proper {n a : Nat} :
    RoughMark n a → ProperMark n a → False := by
  intro hr ⟨p, hp, hpd, hle⟩
  rcases hr with h1 | hr
  · rw [h1] at hpd
    have := Nat.le_of_dvd (by omega) hpd
    have := hp.two_le
    omega
  · have := hr p hp hpd
    omega

theorem proper_iff_not_rough {n a : Nat} (_h : 1 ≤ n - a) :
    ProperMark n a ↔ ¬ RoughMark n a := by
  constructor
  · intro hprop hrough
    exact not_rough_and_proper hrough hprop
  · intro hnot
    apply Classical.byContradiction
    intro hprop
    apply hnot
    by_cases h1 : n - a = 1
    · exact Or.inl h1
    · right
      intro p hp hpd
      by_cases hle : p ≤ a
      · exact absurd ⟨p, hp, hpd, hle⟩ hprop
      · omega

/-- A prime `> 2` is odd, in the form `p = 2k + 1`. -/
theorem Prime.odd {p : Nat} (hp : Prime p) (hp2 : 2 < p) :
    ∃ k, p = 2 * k + 1 := by
  have hndvd : ¬ 2 ∣ p := by
    intro hd
    rcases hp.2 2 hd with h | h <;> omega
  exact ⟨p / 2, by omega⟩

/-- Distinct primes are coprime. -/
theorem Prime.coprime_of_ne {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) : Nat.Coprime p q := by
  apply coprime_of_forall_prime (by have := hp.two_le; omega)
  intro r hr hrp hrq
  rcases hp.2 r hrp with h | h
  · have := hr.two_le; omega
  · rcases hq.2 r hrq with h1 | h1
    · have := hr.two_le; omega
    · exact hne (h.symm.trans h1)

/-! ## (1) Exact first-window selection through `2q`

    Hypotheses: `2 < q`, every prime `< q` divides `n` (so `n` is
    even; when also `q` is prime and `q ∤ n`, `q` is the least
    omitted prime and is itself selected by the right-hand side).
    Neither primality of `q` nor `q ∤ n` is needed for the iff.
    Conclusion: for `1 ≤ a ≤ 2q`, `a < n`, offset `a` is selected
    iff `a = 1` or `a` is a prime in `[q, 2q]` not dividing `n`.
    (Escape.md states this through `min(2q, n-1)`; `a < n` is the
    strict cutoff.) -/

theorem window_iff {n q : Nat} {sel : Nat → Bool}
    (h : GreedyB n sel) (hq2 : 2 < q)
    (hsmall : ∀ p : Nat, Prime p → p < q → p ∣ n) :
    ∀ a : Nat, 1 ≤ a → a ≤ 2 * q → a < n →
      (sel a = true ↔ a = 1 ∨ (Prime a ∧ q ≤ a ∧ ¬ a ∣ n)) := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro ha1 ha2q han
    constructor
    · intro hsel
      have helig := (h a).mp hsel
      by_cases ha1' : a = 1
      · exact Or.inl ha1'
      · right
        have ha2 : 2 ≤ a := by omega
        -- no prime divisor of `a` is `< q`: it would divide `n` and `n - a`
        have hnosmall : ∀ r : Nat, Prime r → r ∣ a → q ≤ r := by
          intro r hr hra
          by_cases hlt : r < q
          · exfalso
            have hrn : r ∣ n := hsmall r hr hlt
            have hrm : r ∣ (n - a) := Nat.dvd_sub hrn hra
            have hgcd : r ∣ Nat.gcd (n - a) n := Nat.dvd_gcd hrm hrn
            rw [helig.2.2.1] at hgcd
            have := Nat.le_of_dvd (by omega) hgcd
            have := hr.two_le
            omega
          · omega
        -- `a` is prime: a composite `a` has two prime factors `≥ q`,
        -- forcing `a ≥ q^2 > 2q`
        have haprime : Prime a := by
          apply Classical.byContradiction
          intro hnot
          obtain ⟨r, hr, hra⟩ := exists_prime_dvd a ha2
          have hrq : q ≤ r := hnosmall r hr hra
          have hrne : r ≠ a := fun e => hnot (e ▸ hr)
          obtain ⟨s, hs⟩ := hra
          have hs2 : 2 ≤ s := by
            by_cases hs0 : s = 0
            · subst hs0; simp at hs; omega
            · by_cases hs1 : s = 1
              · subst hs1; simp at hs; exact absurd hs.symm hrne
              · omega
          obtain ⟨t, ht, hts⟩ := exists_prime_dvd s hs2
          have hta : t ∣ a := by
            obtain ⟨u, hu⟩ := hts
            exact ⟨r * u, by rw [hs, hu]; exact Nat.mul_left_comm r t u⟩
          have htq : q ≤ t := hnosmall t ht hta
          have hsq : q ≤ s := Nat.le_trans htq (Nat.le_of_dvd (by omega) hts)
          have hge : q * q ≤ a := by
            rw [hs]
            exact Nat.mul_le_mul hrq hsq
          have hgt : 2 * q < q * q :=
            Nat.mul_lt_mul_of_lt_of_le hq2 (Nat.le_refl q) (by omega)
          omega
        have hqa : q ≤ a := hnosmall a haprime (Nat.dvd_refl a)
        have hand : ¬ a ∣ n := by
          intro had
          have ham : a ∣ (n - a) := Nat.dvd_sub had (Nat.dvd_refl a)
          have hgcd : a ∣ Nat.gcd (n - a) n := Nat.dvd_gcd ham had
          rw [helig.2.2.1] at hgcd
          have := Nat.le_of_dvd (by omega) hgcd
          have := haprime.two_le
          omega
        exact ⟨haprime, hqa, hand⟩
    · intro hcase
      apply (h a).mpr
      rcases hcase with rfl | ⟨haprime, hqa, hand⟩
      · refine ⟨ha1, han, ?_, ?_⟩
        · apply coprime_of_forall_prime (by omega : n - 1 ≠ 0)
          intro p hp hpm hpn
          have hp1 : p ∣ 1 := by
            have hsub := Nat.dvd_sub hpn hpm
            have heq : n - (n - 1) = 1 := by omega
            rwa [heq] at hsub
          have := Nat.le_of_dvd (by omega) hp1
          have := hp.two_le
          omega
        · intro c hc hselc
          have hc0 : c = 0 := by omega
          subst hc0
          have := ((h 0).mp hselc).1
          omega
      · refine ⟨ha1, han, ?_, ?_⟩
        · -- anchor: a common prime divides `a`, hence equals `a`
          apply coprime_of_forall_prime (by omega : n - a ≠ 0)
          intro p hp hpm hpn
          have hpa : p ∣ a := by
            have hsub := Nat.dvd_sub hpn hpm
            have heq : n - (n - a) = a := by omega
            rwa [heq] at hsub
          rcases haprime.2 p hpa with h1 | h1
          · have := hp.two_le; omega
          · exact hand (h1 ▸ hpn)
        · intro c hc hselc
          have hc1 : 1 ≤ c := ((h c).mp hselc).1
          have hccase := (ih c hc hc1 (by omega) (by omega)).mp hselc
          -- a common prime `r` is `≥ q`, odd, divides the even
          -- difference `a - c < 2q ≤ 2r`, so `a - c = r`: parity clash
          apply coprime_of_forall_prime (by omega : n - a ≠ 0)
          intro r hr hrm hrc
          have hrq : q ≤ r := by
            by_cases hlt : r < q
            · exfalso
              have hrn : r ∣ n := hsmall r hr hlt
              have hra : r ∣ a := by
                have hsub := Nat.dvd_sub hrn hrm
                have heq : n - (n - a) = a := by omega
                rwa [heq] at hsub
              rcases haprime.2 r hra with h1 | h1
              · have := hr.two_le; omega
              · omega
            · omega
          have hrdiff : r ∣ (a - c) := by
            have hsub := Nat.dvd_sub hrc hrm
            have heq : (n - c) - (n - a) = a - c := by omega
            rwa [heq] at hsub
          obtain ⟨s, hs⟩ := hrdiff
          have hs1 : s = 1 := by
            rcases Nat.lt_trichotomy s 1 with hlt | heq | hgt
            · have hs0 : s = 0 := by omega
              subst hs0; simp at hs; omega
            · exact heq
            · exfalso
              have hge : r * 2 ≤ a - c := by
                rw [hs]
                exact Nat.mul_le_mul_left r (by omega)
              omega
          have hdiff : a - c = r := by rw [hs, hs1, Nat.mul_one]
          obtain ⟨ka, hka⟩ := haprime.odd (by omega)
          obtain ⟨kr, hkr⟩ := hr.odd (by omega)
          have hcodd : ∃ k, c = 2 * k + 1 := by
            rcases hccase with rfl | ⟨hcprime, hcqa, _⟩
            · exact ⟨0, rfl⟩
            · exact hcprime.odd (by omega)
          obtain ⟨kc, hkc⟩ := hcodd
          omega

/-- Window weight is a function of the window alone: two selections
    agreeing on offsets `≤ k` have equal weight through `k`.  With
    `window_iff`, the first-window weight is fixed once the set of
    window primes dividing `n` is fixed — in the mask construction
    below, none of them divide `n`, so the weight is the same for
    every mask. -/
def Wsum (sel : Nat → Bool) : Nat → Rat
  | 0 => 0
  | k + 1 => Wsum sel k + (if sel (k + 1) = true then 1 / ((k + 1 : Nat) : Rat) else 0)

theorem Wsum_ext {sel₁ sel₂ : Nat → Bool} :
    ∀ k : Nat, (∀ a : Nat, 1 ≤ a → a ≤ k → sel₁ a = sel₂ a) →
      Wsum sel₁ k = Wsum sel₂ k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hagree
    show Wsum sel₁ k + _ = Wsum sel₂ k + _
    rw [ih (fun a ha1 hak => hagree a ha1 (by omega)),
      hagree (k + 1) (by omega) (by omega)]

/-! ## (2) Proper criterion for a window prime

    For prime `p` with `q ≤ p` (and the window hypotheses on `n`),
    `p` is proper iff some earlier window prime `r`, `q ≤ r < p`,
    divides `n - p`.  A proper witness `< q` would divide `n`, hence
    `p`; a witness `= p` would give `p ∣ n`. -/

theorem proper_window_iff {n q p : Nat}
    (hsmall : ∀ r : Nat, Prime r → r < q → r ∣ n)
    (hp : Prime p) (hqp : q ≤ p) (hpn : ¬ p ∣ n) (hplt : p < n) :
    ProperMark n p ↔
      ∃ r : Nat, Prime r ∧ q ≤ r ∧ r < p ∧ r ∣ (n - p) := by
  constructor
  · intro ⟨r, hr, hrm, hrle⟩
    have hrne : r ≠ p := by
      intro e
      apply hpn
      have h1 : p ∣ n - p := e ▸ hrm
      have h2 := Nat.dvd_add h1 (Nat.dvd_refl p)
      have heq : n - p + p = n := by omega
      rwa [heq] at h2
    have hrq : q ≤ r := by
      by_cases hlt : r < q
      · exfalso
        have hrn : r ∣ n := hsmall r hr hlt
        have hrp : r ∣ p := by
          have hsub := Nat.dvd_sub hrn hrm
          have heq : n - (n - p) = p := by omega
          rwa [heq] at hsub
        rcases hp.2 r hrp with h1 | h1
        · have := hr.two_le; omega
        · exact hrne h1
      · omega
    exact ⟨r, hr, hrq, by omega, hrm⟩
  · intro ⟨r, hr, _, hrlt, hrm⟩
    exact ⟨r, hr, hrm, by omega⟩

/-! ## (3) Abstract CRT, core-only

    Two coprime moduli by pigeonhole: the residues
    `(s + i*M) % m` for `i < m` are distinct (coprimality), so they
    hit every residue mod `m`, while `(s + i*M) % M = s % M`.
    List form by induction, combining the head modulus with the
    product of the tail.  No Bezout identity is needed. -/

theorem dvd_sub_of_mod_eq {m a b : Nat} (h : a % m = b % m) (hle : b ≤ a) :
    m ∣ a - b := by
  refine ⟨a / m - b / m, ?_⟩
  have ha : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
  have hb : b = m * (b / m) + b % m := (Nat.div_add_mod b m).symm
  by_cases hm : m = 0
  · subst hm; simp at h ⊢; omega
  · have hdiv : b / m ≤ a / m := Nat.div_le_div_right hle
    have hmul : m * (a / m - b / m) = m * (a / m) - m * (b / m) :=
      Nat.mul_sub m (a / m) (b / m)
    omega

theorem nodup_map_of_injOn {l : List Nat} {f : Nat → Nat}
    (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨y, hy, hfy⟩ := hmem
      have hay : a = y :=
        hinj a (by simp) y (by simp [hy]) hfy.symm
      exact hnd.1 (hay ▸ hy)
    · exact ih hnd.2
        (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))

theorem crt_two {m M : Nat} (hm : 0 < m) (hcop : Nat.Coprime m M)
    (r s : Nat) :
    ∃ x : Nat, x % m = r % m ∧ x % M = s % M := by
  have hkey : ∀ x y : Nat, x < m → y < m → x ≤ y → (s + x * M) % m = (s + y * M) % m → x = y := by
    intro x y hx hy hle hxy
    apply Classical.byContradiction
    intro hne
    have hdvd : m ∣ (s + y * M) - (s + x * M) :=
      dvd_sub_of_mod_eq hxy.symm (by
        have h1 : x * M ≤ y * M := Nat.mul_le_mul_right M hle
        omega)
    have heq : (s + y * M) - (s + x * M) = (y - x) * M := by
      have h1 : x * M ≤ y * M := Nat.mul_le_mul_right M hle
      have h2 : (y - x) * M = y * M - x * M := Nat.sub_mul y x M
      omega
    rw [heq] at hdvd
    have hdvd' : m ∣ y - x := hcop.dvd_of_dvd_mul_right hdvd
    have hle2 : m ≤ y - x := Nat.le_of_dvd (by omega) hdvd'
    omega
  have hinj : ∀ x ∈ List.range m, ∀ y ∈ List.range m, (s + x * M) % m = (s + y * M) % m → x = y := by
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    by_cases hle : x ≤ y
    · exact hkey x y hx hy hle hxy
    · exact (hkey y x hy hx (by omega) hxy.symm).symm
  have hnd : ((List.range m).map (fun i => (s + i * M) % m)).Nodup := nodup_map_of_injOn List.nodup_range hinj
  have hlen : ((List.range m).map (fun i => (s + i * M) % m)).length = m := by
    rw [List.length_map, List.length_range]
  have hsub : (List.range m).map (fun i => (s + i * M) % m) ⊆ List.range m := by
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨i, _, rfl⟩ := hv
    rw [List.mem_range]
    exact Nat.mod_lt _ hm
  have hmem : r % m ∈ (List.range m).map (fun i => (s + i * M) % m) := by
    apply Classical.byContradiction
    intro hnot
    have hnd' : ((List.range m).map (fun i => (s + i * M) % m) ++ [r % m]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
      intro v hv w hw
      have hw' : w = r % m := List.mem_singleton.mp hw
      intro hvw
      exact hnot ((hvw.trans hw') ▸ hv)
    have hsub' : (List.range m).map (fun i => (s + i * M) % m) ++ [r % m] ⊆ List.range m := by
      intro v hv
      rw [List.mem_append] at hv
      rcases hv with hv | hv
      · exact hsub hv
      · have hv' : v = r % m := List.mem_singleton.mp hv
        rw [hv', List.mem_range]
        exact Nat.mod_lt _ hm
    have hle := List.Nodup.length_le_of_subset hnd' hsub'
    rw [List.length_append, hlen, List.length_range] at hle
    simp only [List.length_cons, List.length_nil] at hle
    omega
  rw [List.mem_map] at hmem
  obtain ⟨i, _, hi⟩ := hmem
  exact ⟨s + i * M, hi, Nat.add_mul_mod_self_right s i M⟩

theorem prod_pos_of_pos {l : List Nat} (h : ∀ m ∈ l, 0 < m) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h a (by simp))
      (ih (fun m hm => h m (by simp [hm])))

theorem dvd_prod_of_mem {l : List Nat} {m : Nat} (hm : m ∈ l) :
    m ∣ l.prod := by
  induction l with
  | nil => simp at hm
  | cons a t ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨t.prod, rfl⟩
    · obtain ⟨k, hk⟩ := ih hm
      exact ⟨a * k, by rw [hk]; exact Nat.mul_left_comm a m k⟩

theorem coprime_prod_of_forall {a : Nat} {l : List Nat}
    (h : ∀ m ∈ l, Nat.Coprime a m) : Nat.Coprime a l.prod := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.prod_cons, Nat.coprime_mul_iff_right]
    exact ⟨h b (by simp), ih (fun m hm => h m (by simp [hm]))⟩

/-- CRT for a list of distinct pairwise coprime positive moduli,
    with an arbitrary residue function. -/
theorem crt_list {l : List Nat} (hnd : l.Nodup)
    (hpos : ∀ m ∈ l, 0 < m)
    (hcop : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Nat.Coprime x y)
    (f : Nat → Nat) :
    ∃ x : Nat, ∀ m ∈ l, x % m = f m % m := by
  induction l with
  | nil => exact ⟨0, fun m hm => by simp at hm⟩
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have hpos_t : ∀ m ∈ t, 0 < m := fun m hm => hpos m (by simp [hm])
    have hcop_t : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → Nat.Coprime x y :=
      fun x hx y hy => hcop x (by simp [hx]) y (by simp [hy])
    obtain ⟨x₀, hx₀⟩ := ih hnd.2 hpos_t hcop_t
    have hcop_prod : Nat.Coprime a t.prod :=
      coprime_prod_of_forall (fun m hm =>
        hcop a (by simp) m (by simp [hm])
          (fun e => hnd.1 (e ▸ hm)))
    obtain ⟨x, hxa, hxprod⟩ :=
      crt_two (hpos a (by simp)) hcop_prod (f a) x₀
    refine ⟨x, fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hxa
    · have hdvd : m ∣ t.prod := dvd_prod_of_mem hm
      calc x % m = x % t.prod % m := (Nat.mod_mod_of_dvd x hdvd).symm
        _ = x₀ % t.prod % m := by rw [hxprod]
        _ = x₀ % m := Nat.mod_mod_of_dvd x₀ hdvd
        _ = f m % m := hx₀ m hm

/-- CRT solutions are unbounded: adding multiples of the product of
    the moduli preserves every congruence. -/
theorem crt_list_unbounded {l : List Nat} (hnd : l.Nodup)
    (hpos : ∀ m ∈ l, 0 < m)
    (hcop : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Nat.Coprime x y)
    (f : Nat → Nat) (B : Nat) :
    ∃ x : Nat, B < x ∧ ∀ m ∈ l, x % m = f m % m := by
  obtain ⟨x₀, hx₀⟩ := crt_list hnd hpos hcop f
  refine ⟨x₀ + (B + 1) * l.prod, ?_, fun m hm => ?_⟩
  · have hprod : 0 < l.prod := prod_pos_of_pos hpos
    have : B + 1 ≤ (B + 1) * l.prod :=
      Nat.le_mul_of_pos_right _ hprod
    omega
  · obtain ⟨k, hk⟩ := dvd_prod_of_mem hm
    have heq : x₀ + (B + 1) * l.prod = x₀ + ((B + 1) * k) * m := by
      rw [hk]
      congr 1
      rw [Nat.mul_assoc, Nat.mul_comm k m, ← Nat.mul_assoc]
    rw [heq, Nat.add_mul_mod_self_right]
    exact hx₀ m hm

/-! ## (4) Mask residues on the window-prime list

    `Adj ps x y`: `y` is the immediate successor of `x` in `ps`.
    `maskRes T ps x` is Escape.md's prescribed residue at `x`:
    `y - x` if the successor `y` is prescribed proper (`T y`),
    else `1`; the last prime gets residue `1`. -/

inductive Adj : List Nat → Nat → Nat → Prop
  | head {p p' : Nat} {rest : List Nat} : Adj (p :: p' :: rest) p p'
  | tail {a : Nat} {rest : List Nat} {p p' : Nat} :
      Adj rest p p' → Adj (a :: rest) p p'

theorem Adj.mem_left {ps : List Nat} {x y : Nat} (h : Adj ps x y) :
    x ∈ ps := by
  induction h with
  | head => simp
  | tail _ ih => simp [ih]

theorem Adj.mem_right {ps : List Nat} {x y : Nat} (h : Adj ps x y) :
    y ∈ ps := by
  induction h with
  | head => simp
  | tail _ ih => simp [ih]

theorem Adj.lt_of_pairwise {ps : List Nat} {x y : Nat}
    (hpair : ps.Pairwise (· < ·)) (h : Adj ps x y) : x < y := by
  induction h with
  | head =>
    rw [List.pairwise_cons] at hpair
    exact hpair.1 _ (by simp)
  | tail _ ih =>
    rw [List.pairwise_cons] at hpair
    exact ih hpair.2

theorem Adj.exists_cons_cons {ps : List Nat} {x y : Nat}
    (h : Adj ps x y) : ∃ a b t, ps = a :: b :: t := by
  induction h with
  | head => exact ⟨_, _, _, rfl⟩
  | tail _ ih =>
    obtain ⟨a, b, t, rfl⟩ := ih
    exact ⟨_, a, b :: t, rfl⟩

def maskRes (T : Nat → Prop) [DecidablePred T] : List Nat → Nat → Nat
  | [], _ => 1
  | [_], _ => 1
  | p :: p' :: rest, x =>
      if x = p then (if T p' then p' - p else 1)
      else maskRes T (p' :: rest) x

theorem maskRes_adj {T : Nat → Prop} [DecidablePred T]
    {ps : List Nat} {x y : Nat} (hnd : ps.Nodup) (h : Adj ps x y) :
    maskRes T ps x = if T y then y - x else 1 := by
  induction h with
  | head =>
    show maskRes T (_ :: _ :: _) _ = _
    rw [maskRes]
    simp
  | tail hadj ih =>
    rename_i a rest x y
    rw [List.nodup_cons] at hnd
    have hxmem : x ∈ rest := hadj.mem_left
    have hxne : x ≠ a := fun e => hnd.1 (e ▸ hxmem)
    cases rest with
    | nil =>
      obtain ⟨a', b', t', ht'⟩ := hadj.exists_cons_cons
      simp at ht'
    | cons b rest' =>
      cases rest' with
      | nil =>
        obtain ⟨a', b', t', ht'⟩ := hadj.exists_cons_cons
        simp at ht'
      | cons c rest'' =>
        show maskRes T (a :: b :: c :: rest'') x = _
        rw [maskRes]
        simp only [hxne, ite_false]
        exact ih hnd.2

theorem maskRes_spec {T : Nat → Prop} [DecidablePred T] :
    ∀ (ps : List Nat) (x : Nat), x ∈ ps →
      maskRes T ps x = 1 ∨
        ∃ y : Nat, Adj ps x y ∧ T y ∧ maskRes T ps x = y - x := by
  intro ps
  induction ps with
  | nil => intro x hx; simp at hx
  | cons a t ih =>
    intro x hx
    cases t with
    | nil =>
      left
      show maskRes T [a] x = 1
      rw [maskRes]
    | cons b t' =>
      by_cases hxa : x = a
      · subst hxa
        show maskRes T (x :: b :: t') x = 1 ∨ _
        rw [maskRes]
        simp only [ite_true]
        by_cases hTb : T b
        · right
          exact ⟨b, Adj.head, hTb, by rw [ite_eq_left hTb]⟩
        · left
          rw [ite_eq_right hTb]
      · have hx' : x ∈ b :: t' := by
          rcases List.mem_cons.mp hx with h | h
          · exact absurd h hxa
          · exact h
        have hmask : maskRes T (a :: b :: t') x = maskRes T (b :: t') x := by
          show maskRes T (a :: b :: t') x = _
          rw [maskRes]
          simp only [hxa, ite_false]
        rcases ih x hx' with h1 | ⟨y, hadj, hTy, hval⟩
        · left; rw [hmask]; exact h1
        · right
          exact ⟨y, Adj.tail hadj, hTy, by rw [hmask]; exact hval⟩

/-- Every non-head element of a list has an immediate predecessor. -/
theorem exists_adj_pred :
    ∀ (ps : List Nat) (x : Nat), x ∈ ps →
      (∀ h : Nat, ∀ t : List Nat, ps = h :: t → x ≠ h) →
      ∃ y : Nat, Adj ps y x := by
  intro ps
  induction ps with
  | nil => intro x hx; simp at hx
  | cons a t ih =>
    intro x hx hhead
    cases t with
    | nil =>
      exfalso
      have hxa : x = a := by simpa using hx
      exact hhead a [] rfl hxa
    | cons b t' =>
      by_cases hxb : x = b
      · subst hxb
        exact ⟨a, Adj.head⟩
      · have hx' : x ∈ b :: t' := by
          rcases List.mem_cons.mp hx with h | h
          · exact absurd h (hhead a (b :: t') rfl)
          · exact h
        obtain ⟨y, hadj⟩ := ih x hx' (fun h t' ht => by
          have : h = b := by
            have := congrArg List.head? ht
            simpa using this.symm
          subst this
          exact hxb)
        exact ⟨y, Adj.tail hadj⟩

/-! ## Prime lists below a bound (for the fixed-`q` instantiation) -/

def isPrimeB (p : Nat) : Bool :=
  decide (2 ≤ p) &&
    (List.range p).all (fun d => decide (¬ d ∣ p ∨ d = 1 ∨ d = p))

theorem isPrimeB_iff {p : Nat} : isPrimeB p = true ↔ Prime p := by
  unfold isPrimeB Prime
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro ⟨h2, hall⟩
    refine ⟨of_decide_eq_true h2, fun d hd => ?_⟩
    by_cases hdlt : d < p
    · have := hall d (List.mem_range.mpr hdlt)
      have hdec : ¬ d ∣ p ∨ d = 1 ∨ d = p := of_decide_eq_true this
      rcases hdec with h | h | h
      · exact absurd hd h
      · exact Or.inl h
      · exact Or.inr h
    · have hle : d ≤ p := by
        by_cases hp0 : p = 0
        · subst hp0; simp at h2
        · exact Nat.le_of_dvd (by omega) hd
      exact Or.inr (by omega)
  · intro ⟨h2, hdiv⟩
    refine ⟨decide_eq_true h2, fun d _ => ?_⟩
    apply decide_eq_true
    by_cases hd : d ∣ p
    · rcases hdiv d hd with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact Or.inl hd

def primesBelow (N : Nat) : List Nat :=
  (List.range N).filter isPrimeB

theorem mem_primesBelow {N p : Nat} :
    p ∈ primesBelow N ↔ Prime p ∧ p < N := by
  unfold primesBelow
  rw [List.mem_filter, List.mem_range, isPrimeB_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

theorem primesBelow_nodup (N : Nat) : (primesBelow N).Nodup :=
  List.Sublist.nodup List.filter_sublist List.nodup_range

theorem primesBelow_pairwise (N : Nat) :
    (primesBelow N).Pairwise (· < ·) :=
  List.Pairwise.filter isPrimeB List.pairwise_lt_range

def windowPrimes (q : Nat) : List Nat :=
  (primesBelow (2 * q)).filter (fun p => decide (q ≤ p))

theorem mem_windowPrimes {q p : Nat} :
    p ∈ windowPrimes q ↔ Prime p ∧ q ≤ p ∧ p < 2 * q := by
  unfold windowPrimes
  rw [List.mem_filter, mem_primesBelow]
  constructor
  · intro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, of_decide_eq_true h3, h2⟩
  · intro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h3⟩, decide_eq_true h2⟩

theorem windowPrimes_nodup (q : Nat) : (windowPrimes q).Nodup :=
  List.Sublist.nodup List.filter_sublist (primesBelow_nodup (2 * q))

theorem windowPrimes_pairwise (q : Nat) :
    (windowPrimes q).Pairwise (· < ·) :=
  List.Pairwise.filter _ (primesBelow_pairwise (2 * q))

/-- The prescribed residue at a window prime is a genuine nonzero
    residue: `0 < maskRes < x`.  In particular it never equals `0`,
    so no window prime divides the constructed `n`. -/
theorem maskRes_pos_lt {q : Nat} (hq2 : 2 < q)
    {T : Nat → Prop} [DecidablePred T]
    {x : Nat} (hx : x ∈ windowPrimes q) :
    0 < maskRes T (windowPrimes q) x ∧
      maskRes T (windowPrimes q) x < x := by
  have hxb := mem_windowPrimes.mp hx
  rcases maskRes_spec (T := T) (windowPrimes q) x hx with h1 | ⟨y, hadj, _, hval⟩
  · rw [h1]; omega
  · have hyb := mem_windowPrimes.mp hadj.mem_right
    have hlt : x < y :=
      hadj.lt_of_pairwise (windowPrimes_pairwise q)
    rw [hval]
    omega

theorem mod_eq_of_dvd_sub {r n p : Nat} (h : r ∣ n - p) (hle : p ≤ n) :
    n % r = p % r := by
  obtain ⟨k, hk⟩ := h
  have hk2 : n - p = k * r := by rw [hk, Nat.mul_comm]
  have heq : n = p + k * r := by omega
  rw [heq, Nat.add_mul_mod_self_right]

theorem mod_eq_sub {p r : Nat} (hrp : r < p) (hlt : p - r < r) :
    p % r = p - r := by
  have heq : p = (p - r) + 1 * r := by omega
  calc p % r = ((p - r) + 1 * r) % r := congrArg (· % r) heq
    _ = (p - r) % r := Nat.add_mul_mod_self_right _ _ _
    _ = p - r := Nat.mod_eq_of_lt hlt

/-- **Mask realizability (Escape.md, Lean-certified here).**
    Fix an odd prime `q` and any prescribed set `T` of window primes
    with `q ∉ T`.  For every bound `B` there is `n > B` (hence
    infinitely many such `n`) such that:
    * every prime `< q` divides `n`, `q ∤ n` (least omitted prime
      is `q`), `n` is even, `2q < n`;
    * the anchored selection through `2q` is exactly `1` together
      with all primes in `[q, 2q)` — the same for every mask, so
      the first-window weight is mask-independent (`Wsum_ext`);
    * a window prime `p` is proper iff `T p`, and rough iff `¬ T p`.
    In particular the rough contribution beyond offset `1` can be
    zero (all-proper mask) or everything (all-rough mask) with the
    selection and its weight unchanged.  Nothing is claimed about
    offsets `> 2q`. -/
theorem mask_realizable {q : Nat} (hq : Prime q) (hq2 : 2 < q)
    (T : Nat → Prop) [DecidablePred T] (hTq : ¬ T q) (B : Nat) :
    ∃ n : Nat, B < n ∧ 2 * q < n ∧ 2 ∣ n ∧
      (∀ p : Nat, Prime p → p < q → p ∣ n) ∧ ¬ q ∣ n ∧
      (∀ sel : Nat → Bool, GreedyB n sel →
        ∀ a : Nat, 1 ≤ a → a ≤ 2 * q → a < n →
          (sel a = true ↔ a = 1 ∨ (Prime a ∧ q ≤ a ∧ ¬ a ∣ n))) ∧
      (∀ p : Nat, Prime p → q ≤ p → p < 2 * q →
        (ProperMark n p ↔ T p)) ∧
      (∀ p : Nat, Prime p → q ≤ p → p < 2 * q →
        (RoughMark n p ↔ ¬ T p)) ∧
      (∀ sel : Nat → Bool, GreedyB n sel →
        ∀ p : Nat, Prime p → q ≤ p → p < 2 * q → sel p = true) := by
  -- CRT over all primes `< 2q`: residue `0` below `q`, prescribed
  -- mask residue at window primes.
  obtain ⟨n, hnB, hnmod⟩ := crt_list_unbounded
    (primesBelow_nodup (2 * q))
    (fun m hm => by
      have := (mem_primesBelow.mp hm).1.two_le; omega)
    (fun x hx y hy hxy =>
      Prime.coprime_of_ne (mem_primesBelow.mp hx).1
        (mem_primesBelow.mp hy).1 hxy)
    (fun p => if p < q then 0 else maskRes T (windowPrimes q) p)
    (B + 2 * q)
  have hn2q : 2 * q < n := by omega
  have hsmall : ∀ p : Nat, Prime p → p < q → p ∣ n := by
    intro p hp hpq
    have hmem : p ∈ primesBelow (2 * q) :=
      mem_primesBelow.mpr ⟨hp, by omega⟩
    have hcong := hnmod p hmem
    rw [ite_eq_left hpq] at hcong
    exact Nat.dvd_iff_mod_eq_zero.mpr (by simpa using hcong)
  have hwindow_mod : ∀ p : Nat, Prime p → q ≤ p → p < 2 * q →
      n % p = maskRes T (windowPrimes q) p := by
    intro p hp hqp hp2q
    have hmem : p ∈ primesBelow (2 * q) :=
      mem_primesBelow.mpr ⟨hp, hp2q⟩
    have hcong := hnmod p hmem
    rw [ite_eq_right (by omega : ¬ p < q)] at hcong
    have hlt : maskRes T (windowPrimes q) p < p :=
      (maskRes_pos_lt hq2 (mem_windowPrimes.mpr ⟨hp, hqp, hp2q⟩)).2
    rwa [Nat.mod_eq_of_lt hlt] at hcong
  have hwindow_ndvd : ∀ p : Nat, Prime p → q ≤ p → p < 2 * q →
      ¬ p ∣ n := by
    intro p hp hqp hp2q hpdvd
    have hpos : 0 < maskRes T (windowPrimes q) p :=
      (maskRes_pos_lt hq2 (mem_windowPrimes.mpr ⟨hp, hqp, hp2q⟩)).1
    have hmod := hwindow_mod p hp hqp hp2q
    rw [Nat.dvd_iff_mod_eq_zero.mp hpdvd] at hmod
    omega
  have hqn : ¬ q ∣ n := hwindow_ndvd q hq (Nat.le_refl q) (by omega)
  have hproper : ∀ p : Nat, Prime p → q ≤ p → p < 2 * q →
      (ProperMark n p ↔ T p) := by
    intro p hp hqp hp2q
    have hpn : ¬ p ∣ n := hwindow_ndvd p hp hqp hp2q
    constructor
    · intro hprop
      obtain ⟨r, hr, hqr, hrp, hrm⟩ :=
        (proper_window_iff hsmall hp hqp hpn (by omega)).mp hprop
      have hr2q : r < 2 * q := by omega
      -- residue at `r` is forced to be `p - r`
      have hres : maskRes T (windowPrimes q) r = p - r := by
        have h1 : n % r = maskRes T (windowPrimes q) r :=
          hwindow_mod r hr hqr hr2q
        have h2 : n % r = p % r :=
          mod_eq_of_dvd_sub hrm (by omega)
        have h3 : p % r = p - r :=
          mod_eq_sub hrp (by omega)
        omega
      rcases maskRes_spec (T := T) (windowPrimes q) r
          (mem_windowPrimes.mpr ⟨hr, hqr, hr2q⟩) with
        h1 | ⟨y, hadj, hTy, hval⟩
      · -- residue `1` would give `p - r = 1`, impossible by parity
        exfalso
        obtain ⟨kp, hkp⟩ := hp.odd (by omega)
        obtain ⟨kr, hkr⟩ := hr.odd (by omega)
        omega
      · have hyb := mem_windowPrimes.mp hadj.mem_right
        have hlt : r < y :=
          hadj.lt_of_pairwise (windowPrimes_pairwise q)
        have hyp : y = p := by omega
        exact hyp ▸ hTy
    · intro hTp
      have hpq : p ≠ q := fun e => hTq (e ▸ hTp)
      -- immediate predecessor `x` of `p` in the window list
      have hhead : ∀ h : Nat, ∀ t : List Nat,
          windowPrimes q = h :: t → p ≠ h := by
        intro h t ht
        have hqmem : q ∈ windowPrimes q :=
          mem_windowPrimes.mpr ⟨hq, Nat.le_refl q, by omega⟩
        have hhbound : q ≤ h := by
          have hhmem : h ∈ windowPrimes q := by
            rw [ht]; simp
          exact (mem_windowPrimes.mp hhmem).2.1
        have hhq : h = q := by
          rw [ht] at hqmem
          rcases List.mem_cons.mp hqmem with h1 | h1
          · exact h1.symm
          · exfalso
            have hpair := windowPrimes_pairwise q
            rw [ht, List.pairwise_cons] at hpair
            have := hpair.1 q h1
            omega
        omega
      obtain ⟨x, hadj⟩ := exists_adj_pred (windowPrimes q) p
        (mem_windowPrimes.mpr ⟨hp, hqp, hp2q⟩) hhead
      have hxb := mem_windowPrimes.mp hadj.mem_left
      have hxlt : x < p :=
        hadj.lt_of_pairwise (windowPrimes_pairwise q)
      have hres : maskRes T (windowPrimes q) x = p - x := by
        rw [maskRes_adj (windowPrimes_nodup q) hadj, ite_eq_left hTp]
      have hdvd : x ∣ n - p := by
        apply dvd_sub_of_mod_eq _ (by omega)
        have h1 : n % x = maskRes T (windowPrimes q) x :=
          hwindow_mod x hxb.1 hxb.2.1 hxb.2.2
        have h2 : p % x = p - x := mod_eq_sub hxlt (by omega)
        omega
      exact (proper_window_iff hsmall hp hqp hpn (by omega)).mpr
        ⟨x, hxb.1, hxb.2.1, hxlt, hdvd⟩
  have hprime2 : Prime 2 := ⟨by omega, fun d hd => by
    have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
    by_cases hd0 : d = 0
    · subst hd0; simp at hd
    · omega⟩
  refine ⟨n, by omega, hn2q, hsmall 2 hprime2 (by omega),
    hsmall, hqn, ?_, hproper, ?_, ?_⟩
  · intro sel hsel
    exact window_iff hsel hq2 hsmall
  · intro p hp hqp hp2q
    have hiff := hproper p hp hqp hp2q
    have hrough := proper_iff_not_rough (n := n) (a := p) (by omega)
    constructor
    · intro hr hTp
      exact hrough.mp (hiff.mpr hTp) hr
    · intro hnot
      apply Classical.byContradiction
      intro hr
      exact hnot (hiff.mp (hrough.mpr hr))
  · intro sel hsel p hp hqp hp2q
    exact (window_iff hsel hq2 hsmall p (by omega) (by omega)
      (by omega)).mpr
      (Or.inr ⟨hp, hqp, hwindow_ndvd p hp hqp hp2q⟩)

/-- All-proper mask: every window prime `> q` proper, `q` rough,
    selection unchanged.  Rough weight beyond offset `1` is zero. -/
theorem mask_all_proper {q : Nat} (hq : Prime q) (hq2 : 2 < q)
    (B : Nat) :
    ∃ n : Nat, B < n ∧ 2 * q < n ∧
      (∀ p : Nat, Prime p → q < p → p < 2 * q → ProperMark n p) ∧
      RoughMark n q ∧
      (∀ sel : Nat → Bool, GreedyB n sel →
        ∀ p : Nat, Prime p → q ≤ p → p < 2 * q → sel p = true) := by
  obtain ⟨n, hnB, hn2q, _, _, _, _, hproper, hrough, hsel⟩ :=
    mask_realizable hq hq2 (fun p => p ≠ q) (fun h => h rfl) B
  exact ⟨n, hnB, hn2q,
    fun p hp hqp hp2q => (hproper p hp (by omega) hp2q).mpr (by omega),
    (hrough q hq (Nat.le_refl q) (by omega)).mpr (fun h => h rfl),
    hsel⟩

/-- All-rough mask: every window prime rough, selection unchanged.
    Rough weight beyond offset `1` is the entire remaining window
    weight.  Together with `mask_all_proper`: no positive fraction
    of that weight is necessarily rough, and none is necessarily
    proper. -/
theorem mask_all_rough {q : Nat} (hq : Prime q) (hq2 : 2 < q)
    (B : Nat) :
    ∃ n : Nat, B < n ∧ 2 * q < n ∧
      (∀ p : Nat, Prime p → q ≤ p → p < 2 * q → RoughMark n p) ∧
      (∀ sel : Nat → Bool, GreedyB n sel →
        ∀ p : Nat, Prime p → q ≤ p → p < 2 * q → sel p = true) := by
  obtain ⟨n, hnB, hn2q, _, _, _, _, _, hrough, hsel⟩ :=
    mask_realizable hq hq2 (fun _ => False) (fun h => h) B
  exact ⟨n, hnB, hn2q,
    fun p hp hqp hp2q => (hrough p hp hqp hp2q).mpr (fun h => h),
    hsel⟩

/-- Weight independence across masks: for any two masks, suitable
    `n₁, n₂` have greedy selections agreeing on the whole first
    window, hence equal window weight `Wsum _ (2q)`, while their
    rough/proper splits are the two prescribed masks. -/
theorem mask_weight_independent {q : Nat} (hq : Prime q) (hq2 : 2 < q)
    (T₁ T₂ : Nat → Prop) [DecidablePred T₁] [DecidablePred T₂]
    (hT₁ : ¬ T₁ q) (hT₂ : ¬ T₂ q) :
    ∃ n₁ n₂ : Nat, 2 * q < n₁ ∧ 2 * q < n₂ ∧
      (∀ p : Nat, Prime p → q ≤ p → p < 2 * q →
        (ProperMark n₁ p ↔ T₁ p)) ∧
      (∀ p : Nat, Prime p → q ≤ p → p < 2 * q →
        (ProperMark n₂ p ↔ T₂ p)) ∧
      ∀ sel₁ sel₂ : Nat → Bool, GreedyB n₁ sel₁ → GreedyB n₂ sel₂ →
        Wsum sel₁ (2 * q) = Wsum sel₂ (2 * q) := by
  obtain ⟨n₁, _, hn₁, _, _, _, hwin₁, hproper₁, _, hsel₁⟩ :=
    mask_realizable hq hq2 T₁ hT₁ (2 * q)
  obtain ⟨n₂, _, hn₂, _, _, _, hwin₂, hproper₂, _, hsel₂⟩ :=
    mask_realizable hq hq2 T₂ hT₂ (2 * q)
  refine ⟨n₁, n₂, hn₁, hn₂, hproper₁, hproper₂,
    fun sel₁ sel₂ hsel₁' hsel₂' => Wsum_ext (2 * q) (fun a ha1 ha2q => ?_)⟩
  have key : sel₁ a = true ↔ sel₂ a = true := by
    constructor
    · intro hsel
      rcases (hwin₁ sel₁ hsel₁' a ha1 ha2q (by omega)).mp hsel with
        rfl | ⟨haprime, hqa, _⟩
      · exact (hwin₂ sel₂ hsel₂' 1 (by omega) (by omega)
          (by omega)).mpr (Or.inl rfl)
      · have ha2q' : a < 2 * q := by
          by_cases heq : a = 2 * q
          · exfalso
            rcases haprime.2 q ⟨2, by rw [heq]; exact (Nat.mul_comm q 2).symm⟩ with
              h1 | h1 <;> omega
          · omega
        exact hsel₂ sel₂ hsel₂' a haprime hqa ha2q'
    · intro hsel
      rcases (hwin₂ sel₂ hsel₂' a ha1 ha2q (by omega)).mp hsel with
        rfl | ⟨haprime, hqa, _⟩
      · exact (hwin₁ sel₁ hsel₁' 1 (by omega) (by omega)
          (by omega)).mpr (Or.inl rfl)
      · have ha2q' : a < 2 * q := by
          by_cases heq : a = 2 * q
          · exfalso
            rcases haprime.2 q ⟨2, by rw [heq]; exact (Nat.mul_comm q 2).symm⟩ with
              h1 | h1 <;> omega
          · omega
        exact hsel₁ sel₁ hsel₁' a haprime hqa ha2q'
  by_cases h1 : sel₁ a = true
  · rw [h1, key.mp h1]
  · have h2 : sel₂ a ≠ true := fun h => h1 (key.mpr h)
    cases e1 : sel₁ a with
    | false =>
      cases e2 : sel₂ a with
      | false => rfl
      | true => exact absurd e2 h2
    | true => exact absurd e1 h1

/-! ## Finite controls (positive, falsifier, boundary) -/

-- positive: prime test and window lists
example : isPrimeB 2 = true := by decide
example : isPrimeB 7 = true := by decide
example : windowPrimes 3 = [3, 5] := by decide
example : windowPrimes 5 = [5, 7] := by decide
example : windowPrimes 7 = [7, 11, 13] := by decide
-- falsifier: composites and `1` are not prime; `2q` is never a
-- window prime (boundary: strict `< 2q`)
example : isPrimeB 1 = false := by decide
example : isPrimeB 9 = false := by decide
example : 6 ∉ windowPrimes 3 := by decide
example : 3 ∉ windowPrimes 5 := by decide
-- mask residues at `q = 3`: all-proper prescribes `5 - 3 = 2`,
-- all-rough prescribes `1`, last prime always `1` (boundary)
example : maskRes (fun p => p ≠ 3) [3, 5] 3 = 2 := by decide
example : maskRes (fun _ => False) [3, 5] 3 = 1 := by decide
example : maskRes (fun p => p ≠ 3) [3, 5] 5 = 1 := by decide
-- `q = 3` representatives: `n = 8` (all-proper: residues
-- `0,2,1 mod 2,3,5`) vs `n = 16` (all-rough: residues `0,1,1`);
-- offset `5` is proper at `8` and rough at `16`.  (Escape.md's
-- `n = 10` comparison does not select offset `5` at all, since
-- `5 ∣ 10`; it is not a mask representative in this sense.)
example : ProperMark 8 5 :=
  ⟨3, ⟨by omega, fun d hd => by
    have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
    by_cases hd0 : d = 0
    · subst hd0; simp at hd
    · by_cases hd2 : d = 2
      · subst hd2; exfalso; exact (by decide : ¬ (2 : Nat) ∣ 3) hd
      · omega⟩, by decide, by omega⟩
example : ¬ ProperMark 16 5 := by
  intro hprop
  have hprime5 : Prime 5 := ⟨by omega, fun d hd => by
    have hle : d ≤ 5 := Nat.le_of_dvd (by omega) hd
    by_cases hd0 : d = 0
    · subst hd0; simp at hd
    · by_cases hd2 : d = 2
      · subst hd2; exfalso; exact (by decide : ¬ (2 : Nat) ∣ 5) hd
      · by_cases hd3 : d = 3
        · subst hd3; exfalso; exact (by decide : ¬ (3 : Nat) ∣ 5) hd
        · by_cases hd4 : d = 4
          · subst hd4; exfalso; exact (by decide : ¬ (4 : Nat) ∣ 5) hd
          · omega⟩
  obtain ⟨r, hr, hqr, hrp, hrm⟩ :=
    (proper_window_iff (n := 16) (q := 3)
      (fun p hp hp3 => by
        have : p = 2 := by have := hp.two_le; omega
        subst this; decide)
      hprime5 (by omega) (by decide) (by omega)).mp hprop
  have hrle : r ≤ 16 - 5 := Nat.le_of_dvd (by omega) hrm
  have hr2 := hr.two_le
  -- `r ∈ {3, 4}`; `4` is not prime and `3 ∤ 11`
  by_cases hr3 : r = 3
  · subst hr3; exfalso; exact (by decide : ¬ (3 : Nat) ∣ 16 - 5) hrm
  · have hr4 : r = 4 := by omega
    subst hr4
    rcases hr.2 2 (by decide) with h | h <;> omega
-- CRT control: coprime moduli hit prescribed residues
example : ∃ x : Nat, x % 3 = 2 ∧ x % 5 = 1 :=
  crt_two (by omega) (by decide) 2 1

end Erdos460NovelCore

#print axioms Erdos460NovelCore.window_iff
#print axioms Erdos460NovelCore.proper_window_iff
#print axioms Erdos460NovelCore.crt_two
#print axioms Erdos460NovelCore.crt_list
#print axioms Erdos460NovelCore.crt_list_unbounded
#print axioms Erdos460NovelCore.maskRes_adj
#print axioms Erdos460NovelCore.maskRes_spec
#print axioms Erdos460NovelCore.mask_realizable
#print axioms Erdos460NovelCore.mask_all_proper
#print axioms Erdos460NovelCore.mask_all_rough
#print axioms Erdos460NovelCore.mask_weight_independent
