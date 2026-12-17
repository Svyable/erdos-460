import FirstHitTriangle

set_option autoImplicit false
set_option warningAsError true

/-!
# All-integer-scaled reciprocal injection for actual first-hit primes

No asymptotic or prime-distribution hypotheses. The first-hit, product
injectivity and owner support conditions are assembled into one finite
cost bound, for *every* integer scaling K. If K is a common multiple
of all selected offsets, the inequality is exactly the rational
harmonic inequality after division by K.
-/

namespace Erdos460.Acquisition.FirstHit
open Erdos460.Acquisition

/-- Finite injectivity automatically transfers any nonnegative Nat weight. -/
theorem weighted_list_injection (w : Nat → Nat) {xs ys : List Nat}
    (hn : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    (xs.map w).sum ≤ (ys.map w).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hn
    have hmem : a ∈ ys := hsub a (by simp)
    have htail : ∀ x ∈ xs, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := by
        intro he
        subst x
        exact ha hx
      exact (List.mem_erase_of_ne hne).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have hh := ih hxs htail
    have he := ((List.perm_cons_erase hmem).map w).sum_nat
    simp only [List.map_cons, List.sum_cons] at he ⊢
    omega

/-- Owner images of large-product primes are pairwise distinct. -/
theorem large_owner_list_nodup {n : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (ps : List Nat) (hn : ps.Nodup)
    (hp : ∀ p ∈ ps, Prime p)
    (hpn : ∀ p ∈ ps, p < n)
    (hprod : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → n < p*q) :
    (ps.map tau).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
  intro p q hpm hqm hne
  exact product_large_prime_owners_injective h
    (hp p hpm) (hp q hqm) hne
    (hpn p hpm) (hpn q hqm) (hprod p hpm q hqm hne)

/-- Every non-anchor prime is represented in the genuine positive
cost support, without counting its prime factors as extra offsets. -/
theorem prime_owner_in_cost_support {n p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hpn : p < n)
    (hnot : ¬ p ∣ n) :
    tau p ∈ costSupport n tau := by
  classical
  have hs : Schedule n tau := ledger_to_schedule h
  have hdl := prime_deadline hs hp (by omega : p ≤ n)
  have htn : tau p < n := by have := hp.1; omega
  have hpos : 0 < tau p := by
    by_cases he : tau p = 0
    · have hn0 : 0 < n := by omega
      exact False.elim (hnot ((anchor_owner hs hn0 hp).mp he))
    · omega
  unfold costSupport
  rw [List.mem_filter, List.mem_range]
  refine ⟨htn, ?_⟩
  simp only [decide_eq_true_eq]
  exact ⟨hpos, Or.inr ⟨p,hp,rfl⟩⟩

/-- Exact scaled-harmonic lower bound for any finite collection of
genuine unshadowed first-hit primes with pairwise products above n.

This is one full same-endpoint step across the Lean greedy cost support;
only an all-endpoint arithmetic supply remains before asymptotic growth. -/
theorem first_hit_scaled_reciprocal_lower {n : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (ps : List Nat) (hn : ps.Nodup)
    (hp : ∀ p ∈ ps, Prime p)
    (hpn : ∀ p ∈ ps, p < n)
    (hnot : ∀ p ∈ ps, ¬ p ∣ n)
    (hprod : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → n < p*q)
    (hhit : ∀ p ∈ ps, tau p = n % p) (K : Nat) :
    (ps.map (fun p => K / (n % p))).sum ≤
      ((costSupport n tau).map (fun d => K / d)).sum := by
  have hnd := large_owner_list_nodup h ps hn hp hpn hprod
  have hsub : ∀ b ∈ ps.map tau, b ∈ costSupport n tau := by
    intro b hb
    obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp hb
    exact prime_owner_in_cost_support h (hp p hpm) (hpn p hpm) (hnot p hpm)
  have hmass := weighted_list_injection (fun d => K / d) hnd hsub
  simp only [List.map_map, Function.comp_def] at hmass
  have hrename : ps.map (fun p => K / (n % p)) = ps.map (fun p => K / tau p) := by
    apply List.map_congr_left
    intro p hpm
    rw [hhit p hpm]
  rw [hrename]
  exact hmass

#print axioms weighted_list_injection
#print axioms large_owner_list_nodup
#print axioms prime_owner_in_cost_support
#print axioms first_hit_scaled_reciprocal_lower

end Erdos460.Acquisition.FirstHit
