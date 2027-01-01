module
prelude
public import PrimeDivergence

/-! The unbounded proper mass may be required to come from composite
offsets divisible by 3, at a single fixed centre. -/
@[expose] public section
namespace Erdos460.Acquisition.OddCore

def part (c p : Nat) := sources 271577 p ∧ 3 ∣ c+2*p

def big (c : Nat) := ∀ T, ∃ D, ∀ K, D≤K → T*K ≤ units (part c) K D

theorem pieces (K D : Nat) : units (sources 271577) K D ≤
    units (part 271129) K D + units (part 271577) K D := by
  induction D with
  | zero => simp [units]
  | succ D ih =>
    simp only [units]
    split
    · rename_i hp
      have hnot : ¬3 ∣ D+1 := by
        intro hd
        have := hp.2.2 3 hd
        have := hp.1
        omega
      by_cases h : 3 ∣ 271129+2*(D+1)
      · rw [ite_eq_left (show part 271129 (D+1) from ⟨hp,h⟩)]
        omega
      · have he : D+1=3*((D+1)/3)+1 ∨ D+1=3*((D+1)/3)+2 := by omega
        have hh : 3 ∣ 271577+2*(D+1) := by
          rcases he with he|he
          · exact False.elim (h ⟨90377+2*((D+1)/3),by omega⟩)
          · exact ⟨90527+2*((D+1)/3),by omega⟩
        rw [ite_eq_left (show part 271577 (D+1) from ⟨hp,hh⟩)]
        omega
    · omega

private theorem compare_div (K H a : Nat) (ha : 0<a) (hh : a≤H) :
    H*(K/a) ≤ 2*(K*(H/a)) := by
  have hm := Nat.mod_add_div H a
  have hr := Nat.mod_lt H ha
  have ht := Nat.mul_le_mul_left a (Nat.div_pos hh ha)
  rw [Nat.mul_one] at ht
  have hi := Nat.mul_le_mul_right (K/a) (show H ≤ 2*(a*(H/a)) by omega)
  have hj := Nat.mul_le_mul_right (H/a) (Nat.mul_div_le K a)
  rw [Nat.mul_assoc, Nat.mul_assoc a, Nat.mul_comm (H/a), ← Nat.mul_assoc a] at hi
  omega

theorem compare_units (P : Nat → Prop) (K H D : Nat) (hh : D≤H) :
    H*units P K D ≤ 2*(K*units P H D) := by
  induction D with
  | zero => simp [units]
  | succ D ih =>
    have hi := ih (by omega)
    simp only [units, Nat.mul_add]
    split
    · have := compare_div K H (D+1) (by omega) hh
      omega
    · simp only [Nat.mul_zero, Nat.add_zero]
      omega

theorem choose_centre : ∃ c, (c=271129 ∨ c=271577) ∧ big c := by
  by_cases h : big 271129
  · exact ⟨271129,Or.inl rfl,h⟩
  refine ⟨271577,Or.inr rfl,?_⟩
  unfold big at h
  obtain ⟨t,ht⟩ := Classical.not_forall.mp h
  intro T
  obtain ⟨D,hd⟩ := many 271577 (16*(t+2*T))
  let E := D+1
  have hfail : ¬∀ K, E≤K → t*K ≤ units (part 271129) K E := fun hx => ht ⟨E,hx⟩
  obtain ⟨K,hK⟩ := Classical.not_forall.mp hfail
  have hk : E≤K := Classical.byContradiction fun hn => hK (fun he => False.elim (hn he))
  have hsmall : ¬ t*K ≤ units (part 271129) K E := fun hi => hK (fun _ => hi)
  have hd' := hd K (by unfold E at hk; omega)
  rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc] at hd'
  have hm := mono (sources 271577) K (show D≤E by unfold E; omega)
  have hp := pieces K E
  have hbig : 2*(T*K) ≤ units (part 271577) K E := by omega
  refine ⟨E,?_⟩
  intro H hH
  have hc := compare_units (part 271577) K H E hH
  have hh := Nat.mul_le_mul_left H hbig
  rw [Nat.mul_left_comm H 2, Nat.mul_comm H (T*K), Nat.mul_comm T K,
    Nat.mul_assoc K] at hh
  have hkpos : 0<K := by unfold E at hk; omega
  apply Nat.le_of_mul_le_mul_left _ hkpos
  omega

def triples (n a : Nat) :=
  properChosen n a ∧ 3 ∣ a ∧ 3<a ∧ ¬Prime a

theorem triple_lower {c B n : Nat} (hc : c=271129 ∨ c=271577)
    (h : Profile c B n) (K D : Nat) (hd : c+2*D≤B) :
    units (part c) K D ≤ units (triples n) (3*K) (c+2*D) := by
  induction D with
  | zero => rw [units]; exact Nat.zero_le _
  | succ D ih =>
    have hi := ih (by omega)
    have hle := mono (triples n) (3*K) (x:=c+2*D) (y:=c+2*D+1) (by omega)
    rw [units,show c+2*(D+1)=c+2*D+1+1 by omega,units]
    split
    · rename_i hs
      have hc' := hs.1.1
      have chosen : properChosen n (c+2*D+1+1) :=
        (selected_proper_iff h (selected_greedy n) (by omega) (by omega)).mpr
          ⟨D+1,hs.1.2,by omega,by omega⟩
      have h3 : 3 ∣ c+2*D+1+1 := by have := hs.2; omega
      have ht : triples n (c+2*D+1+1) :=
        ⟨chosen,h3,by omega,fun hp => by have := hp.2 3 h3; omega⟩
      rw [ite_eq_left ht]
      have hdiv : K/(D+1) ≤ 3*K/(c+2*D+1+1) := by
        apply (Nat.le_div_iff_mul_le (by omega)).mpr
        have h₁ := Nat.mul_le_mul_left (K/(D+1)) (show c+2*D+1+1 ≤ (D+1)*3 by omega)
        rw [← Nat.mul_assoc] at h₁
        have h₂ := Nat.div_mul_le_self K (D+1)
        omega
      omega
    · omega

/-- This is a separation on arbitrarily long prefixes. There is one
fixed c for the entire assertion. No uniform bound beyond B is claimed. -/
theorem separation : ∃ c, (c=271129 ∨ c=271577) ∧
    ∀ T, ∃ L, ∀ B, L≤B →
    (∀ N, ∃ n, N<n ∧ Profile c B n) ∧
    ∀ n, Profile c B n →
      (∀ t, Prime t → c<t → t≤B → ¬t ∣ n ∧ ∃ q, Prime q ∧ q ∣ n-t ∧ 2*q<t) ∧
      ∀ K, B≤K → units (roughAfter n c) (3*K) B ≤ 3*K ∧
        T*(3*K) ≤ units (triples n) (3*K) B := by
  obtain ⟨c,hc,h⟩ := choose_centre
  refine ⟨c,hc,?_⟩
  intro T
  obtain ⟨D,hd⟩ := h (3*T)
  refine ⟨c+2*D,?_⟩
  intro B hB
  refine ⟨fun N => realize (by omega) (by omega) B N,?_⟩
  intro n hn
  refine ⟨fun _ => prime_block hc hn,?_⟩
  intro K hk
  refine ⟨rough_bound hn _,?_⟩
  have hi := hd K (by omega)
  rw [Nat.mul_assoc, Nat.mul_left_comm 3 T] at hi
  exact Nat.le_trans hi (Nat.le_trans (triple_lower hc hn K D hB) (mono _ _ hB))

#print axioms choose_centre
#print axioms separation
end Erdos460.Acquisition.OddCore
