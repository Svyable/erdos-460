import Delay

namespace Erdos460.Chronology
open MiddleDelay

/-- Same anchor and strict range, but no rejection-order condition. -/
def UnorderedMaximal (n : Nat) (B : Nat → Prop) : Prop :=
  (∀ a, B a → 0<a ∧ a<n ∧ Nat.Coprime (n-a) n) ∧
  (∀ a b, B a → B b → a≠b → Nat.Coprime (n-a) (n-b)) ∧
  ∀ a, 0<a → a<n → Nat.Coprime (n-a) n → ¬ B a →
    ∃ b, B b ∧ b≠a ∧ ¬ Nat.Coprime (n-a) (n-b)

/-- Comparator only: the opposite order is NOT the original scan. -/
def ReverseScan (n : Nat) (B : Nat → Prop) : Prop :=
  (∀ a, B a → 0<a ∧ a<n) ∧
  ∀ a, 0<a → a<n →
    (B a ↔ Nat.Coprime (n-a) n ∧
      ∀ b, B b → a<b → Nat.Coprime (n-a) (n-b))

def PrimePacking (n a : Nat) : Prop :=
  0<a ∧ a<n ∧ Nat.Coprime (n-a) n ∧
    (n-a=1 ∨ Prime (n-a))

theorem prime_packing_pairwise {n a b : Nat} (ha : PrimePacking n a)
    (hb : PrimePacking n b) (hne : a≠b) :
    Nat.Coprime (n-a) (n-b) := by
  rcases ha.2.2.2 with he | hp
  · rw [he]; exact Nat.coprime_one_left _
  rcases hb.2.2.2 with he | hq
  · rw [he]; exact Nat.coprime_one_right _
  · exact distinct_prime_coprime hq hp (by
      intro he
      have ha' := ha.2.1
      have hb' := hb.2.1
      exact hne (by omega))

/-- If a composite eligible mark is missing from the packing, a genuine
    selected prime mark covers it, but strictly LATER in the original scan. -/
theorem late_cover {n a : Nat} (ha : 0<a) (han : a<n)
    (hco : Nat.Coprime (n-a) n) (hmiss : ¬ PrimePacking n a) :
    ∃ b, PrimePacking n b ∧ a<b ∧ ¬ Nat.Coprime (n-a) (n-b) := by
  have hm : 1<n-a := by
    by_cases he : n-a=1
    · exact False.elim (hmiss ⟨ha,han,hco,Or.inl he⟩)
    · omega
  obtain ⟨p,hp,hd⟩ := prime_factor (n-a) hm
  have hle := Nat.le_of_dvd (by omega : 0<n-a) hd
  have hlt : p<n-a := by
    by_cases he : p=n-a
    · exact False.elim (hmiss ⟨ha,han,hco,Or.inr (he ▸ hp)⟩)
    · omega
  have hpco : Nat.Coprime p n := by
    by_cases hh : Nat.Coprime p n
    · exact hh
    · obtain ⟨q,hq,hqp,hqn⟩ := common_prime (by have := hp.1; omega) hh
      exact False.elim (not_coprime hq (Nat.dvd_trans hqp hd) hqn hco)
  have hpp : 0<p := by have := hp.1; omega
  have he : n-(n-p)=p := by omega
  refine ⟨n-p,⟨by omega,by omega,?_,?_⟩,by omega,?_⟩
  · rwa [he]
  · right; rwa [he]
  · rw [he]
    exact not_coprime hp hd (Nat.dvd_refl p)

theorem prime_packing_maximal (n : Nat) : UnorderedMaximal n (PrimePacking n) := by
  refine ⟨fun a h => ⟨h.1,h.2.1,h.2.2.1⟩,?_,?_⟩
  · intro a b ha hb hne
    exact prime_packing_pairwise ha hb hne
  · intro a ha han hco hm
    obtain ⟨b,hb,hlt,hc⟩ := late_cover ha han hco hm
    exact ⟨b,hb,by omega,hc⟩

/-- No selected prime-only mark can block an earlier (smaller) offset. -/
theorem no_early_cover {n a b : Nat} (ha : a<n) (hb : PrimePacking n b)
    (hba : b<a) : Nat.Coprime (n-a) (n-b) := by
  rcases hb.2.2.2 with he | hp
  · rw [he]; exact Nat.coprime_one_right _
  · by_cases hc : Nat.Coprime (n-a) (n-b)
    · exact hc
    · obtain ⟨q,hq,hqa,hqb⟩ := common_prime (by omega) hc
      have he : q=n-b := (hp.2 q hqb).resolve_left (by have := hq.1; omega)
      have hle := Nat.le_of_dvd (by omega : 0<n-a) hqa
      omega

/-- The cheap unordered packing is itself a genuine reverse-order
    greedy scan, without altering the anchor or the strict range. -/
theorem prime_packing_reverse (n : Nat) : ReverseScan n (PrimePacking n) := by
  refine ⟨fun a ha => ⟨ha.1,ha.2.1⟩,?_⟩
  intro a ha han
  constructor
  · intro h
    exact ⟨h.2.2.1,fun b hb hlt =>
      prime_packing_pairwise h hb (by omega)⟩
  · intro h
    by_cases hm : PrimePacking n a
    · exact hm
    · obtain ⟨b,hb,hlt,hc⟩ := late_cover ha han h.1 hm
      exact False.elim (hc (h.2 b hb hlt))

/-- Positive shifted wheel: a=p-h is strictly rough at n, not merely
    anchor-eligible. This concerns the original forward scan. -/
theorem shifted_prime_rough {n h p Y : Nat}
    (hh : 0<h) (hhp : h<p) (hpn : p<n+h) (hp : Prime p) (hpY : p≤Y)
    (hW : Anchored (n+h) Y) :
    ∀ q, Prime q → q ∣ n-(p-h) → p-h<q := by
  intro q hq hd
  by_cases hlt : p-h<q
  · exact hlt
  · have hqY : q≤Y := by omega
    have hqn := hW q hq hqY
    have he : n-(p-h)+p=n+h := by omega
    have hqp : q∣p := by
      have hsub := Nat.dvd_sub hqn hd
      have hdiff : n+h-(n-(p-h))=p := by omega
      rwa [hdiff] at hsub
    have heq : q=p := (hp.2 q hqp).resolve_left (by have := hq.1; omega)
    omega

theorem rough_selected {n a : Nat} {B : Nat → Prop} (hS : Scan n B)
    (ha : 0<a) (han : a<n)
    (hR : ∀ p, Prime p → p∣n-a → a<p) : B a := by
  apply (hS.2 a ha han).mpr
  constructor
  · by_cases hc : Nat.Coprime (n-a) n
    · exact hc
    · obtain ⟨p,hp,hd,hn⟩ := common_prime (by omega) hc
      have hsub := Nat.dvd_sub hn hd
      have he : n-(n-a)=a := by omega
      rw [he] at hsub
      have hle := Nat.le_of_dvd ha hsub
      have hgt := hR p hp hd
      omega
  · intro b hb hba
    by_cases hc : Nat.Coprime (n-a) (n-b)
    · exact hc
    · obtain ⟨p,hp,hd,hdb⟩ := common_prime (by omega) hc
      have hsub := Nat.dvd_sub hdb hd
      have he : (n-b)-(n-a)=a-b := by omega
      rw [he] at hsub
      have hle := Nat.le_of_dvd (by omega : 0<a-b) hsub
      have hgt := hR p hp hd
      omega

/-- Same actual endpoint, forced forward but absent in the globally
    maximal prime packing; every packing witness is later. -/
theorem shifted_wheel_separation {n h p Y : Nat} {B : Nat → Prop}
    (hS : Scan n B) (hh : 0<h) (hhp : h<p) (hheight : 2*p<n+h)
    (hp : Prime p) (hpY : p≤Y) (hW : Anchored (n+h) Y) :
    B (p-h) ∧ ¬ PrimePacking n (p-h) ∧
      ∀ b, PrimePacking n b → b<p-h →
        Nat.Coprime (n-(p-h)) (n-b) := by
  have hpn : p<n+h := by omega
  have ha : 0<p-h := by omega
  have han : p-h<n := by omega
  have hR := shifted_prime_rough hh hhp hpn hp hpY hW
  have hsel := rough_selected hS ha han hR
  have hpd : p∣n-(p-h) := by
    have hd := Nat.dvd_sub (hW p hp hpY) (Nat.dvd_refl p)
    have he : n+h-p=n-(p-h) := by omega
    rwa [he] at hd
  refine ⟨hsel,?_,fun b hb hlt => no_early_cover han hb hlt⟩
  intro hpack
  rcases hpack.2.2.2 with he | hprime
  · have := hp.1
    omega
  · have he : p=n-(p-h) := (hprime.2 p hpd).resolve_left (by have := hp.1; omega)
    omega

theorem prime_three : Prime 3 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0<3) hd
  have hcases : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact False.elim ((by decide : ¬ (0:Nat)∣3) hd)
  · exact Or.inl rfl
  · exact False.elim ((by decide : ¬ (2:Nat)∣3) hd)
  · exact Or.inr rfl

theorem small_marks {n a : Nat} (hn : n≤4) (ha : 0<a) (han : a<n) :
    n-a=1 ∨ Prime (n-a) := by
  have h : n-a=1 ∨ n-a=2 ∨ n-a=3 := by omega
  rcases h with h | h | h
  · exact Or.inl h
  · right; rw [h]; exact prime_two
  · right; rw [h]; exact prime_three

theorem no_smaller_difference {n : Nat} {B : Nat → Prop}
    (hn : n≤4) (hS : Scan n B) (a : Nat) :
    B a ↔ PrimePacking n a := by
  have hf : ∀ b, B b → PrimePacking n b := by
    intro b hb
    obtain ⟨hb0,hbn⟩ := hS.1 b hb
    exact ⟨hb0,hbn,((hS.2 b hb0 hbn).mp hb).1,small_marks hn hb0 hbn⟩
  constructor
  · exact hf a
  · intro hp
    apply (hS.2 a hp.1 hp.2.1).mpr
    exact ⟨hp.2.2.1,fun b hb hlt => prime_packing_pairwise hp (hf b hb) (by omega)⟩

theorem smallest_forward_difference {B : Nat → Prop} (hS : Scan 5 B) :
    B 1 ∧ ¬ PrimePacking 5 1 ∧ PrimePacking 5 3 := by
  refine ⟨one_selected hS (by decide),?_,?_⟩
  · intro h
    rcases h.2.2.2 with h | h
    · exact (by decide : ¬ (5-1=1)) h
    · have he := h.2 2 (by decide)
      rcases he with he | he <;> omega
  · exact ⟨by decide,by decide,by decide,Or.inr prime_two⟩

#print axioms prime_packing_pairwise
#print axioms late_cover
#print axioms prime_packing_maximal
#print axioms no_early_cover
#print axioms prime_packing_reverse
#print axioms shifted_prime_rough
#print axioms rough_selected
#print axioms shifted_wheel_separation
#print axioms no_smaller_difference
#print axioms smallest_forward_difference
end Erdos460.Chronology
