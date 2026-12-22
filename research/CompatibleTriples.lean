import ProblemSpec

/-! A one-step, scan-free lower test for anchored #460, and its obstruction. -/
namespace Erdos460.CompatibleTriples

def First (n m : ℕ) : Prop :=
  m ∈ Finset.Ico 1 n ∧ Nat.Coprime m n ∧
    ∀ y, m < y → y < n → Nat.Coprime y n → Nat.Coprime m y

def Free (n D p : ℕ) : Prop := p.Prime ∧ p ≤ D ∧ ¬ p ∣ n

theorem rough_first {n m : ℕ} (h : m ∈ roughSet n) : First n m := by
  classical
  have hm : m ∈ Finset.Ico 1 n ∧ Rough m (n-m) := Finset.mem_filter.mp h
  have aux : ∀ y, m < y → y ≤ n → Nat.Coprime m y := by
    intro y hmy hyn
    by_contra hc
    obtain ⟨p,hp,hm',hy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hmy) (Nat.dvd_sub hy hm')
    rcases hm.2 with he | hr
    · exact hp.not_dvd_one (he ▸ hm' : p ∣ 1)
    · have := hr p hp hm'
      omega
  exact ⟨hm.1, aux n (Finset.mem_Ico.mp hm.1).2 le_rfl,
    fun y h k _ => aux y h k.le⟩

variable {n m D : ℕ} {A : Finset ℕ}

theorem first_selected (G : Greedy true n A) (h : First n m) : m ∈ A := by
  exact G.2.2 m h.1 (fun _ => h.2.1) fun y hy hmy =>
    h.2.2 y hmy (Finset.mem_Ico.mp (G.1.1 hy)).2 (G.2.1 y hy rfl)

/-- An over-rejection requires two different collision primes at the skipped
mark and a third prime in its offset. The first label divides the selected
mark, hence cannot label a second over-rejection in this scan. -/
theorem obstruction (G : Greedy true n A) (hm : m ∈ A) (hf : ¬ First n m) :
    ∃ p q r y z : ℕ, Free n (n-m) p ∧ Free n (n-m) q ∧ Free n (n-m) r ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ m < y ∧ y < z ∧ z ∈ A ∧
      p ∣ m ∧ p ∣ y ∧ q ∣ y ∧ q ∣ z ∧ r ∣ n-y ∧ p+q < n-m := by
  have hmn := Finset.mem_Ico.mp (G.1.1 hm)
  have ex : ∃ y, m < y ∧ y < n ∧ Nat.Coprime y n ∧ ¬ Nat.Coprime m y := by
    by_contra hn
    apply hf
    refine ⟨G.1.1 hm, G.2.1 m hm rfl, ?_⟩
    intro y h k c
    exact of_not_not fun w => hn ⟨y,h,k,c,w⟩
  obtain ⟨y,hmy,hyn,cy,bad⟩ := ex
  obtain ⟨p,hp,pm,py⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have ez : ∃ z ∈ A, y < z ∧ ¬ Nat.Coprime y z := by
    by_contra hn
    apply bad
    refine G.1.2 hm ?_ (ne_of_lt hmy)
    apply G.2.2 y (Finset.mem_Ico.mpr (by omega)) (fun _ => cy)
    intro z hz hyz
    exact of_not_not fun w => hn ⟨z,hz,hyz,w⟩
  obtain ⟨z,hz,hyz,badz⟩ := ez
  obtain ⟨q,hq,qy,qz⟩ := Nat.Prime.not_coprime_iff_dvd.mp badz
  have hzn := (Finset.mem_Ico.mp (G.1.1 hz)).2
  have lp := Nat.le_of_dvd (Nat.sub_pos_of_lt hmy) (Nat.dvd_sub py pm)
  have lq := Nat.le_of_dvd (Nat.sub_pos_of_lt hyz) (Nat.dvd_sub qz qy)
  have l2 := hq.two_le
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (show n-y ≠ 1 by omega)
  have lr := Nat.le_of_dvd (Nat.sub_pos_of_lt hyn) rd
  have avoid : ∀ t : ℕ, t.Prime → t ∣ y → ¬ t ∣ n := by
    intro t ht ty tn
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨t,ht,ty,tn⟩ cy
  have sep : ¬ r ∣ y := by
    intro ry
    apply avoid r hr ry
    simpa only [Nat.sub_add_cancel hyn.le] using Nat.dvd_add rd ry
  have rn : ¬ r ∣ n := by
    intro h
    apply sep
    have eq : n-(n-y) = y := by omega
    rw [← eq]
    exact Nat.dvd_sub h rd
  refine ⟨p,q,r,y,z,⟨hp,by omega,avoid p hp py⟩,⟨hq,by omega,avoid q hq qy⟩,
    ⟨hr,by omega,rn⟩,?_,?_,?_,hmy,hyz,hz,pm,py,qy,qz,rd,by omega⟩
  · intro e
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,e ▸ pm,qz⟩
      (G.1.2 hm hz (by omega))
  · exact fun e => sep (e ▸ py)
  · exact fun e => sep (e ▸ qy)

theorem two_free (G : Greedy true n A) (hd : n-m ≤ D) (u v : ℕ)
    (cover : ∀ p, Free n D p → p = u ∨ p = v) :
    m ∈ A ↔ First n m := by
  refine ⟨fun hm => ?_, first_selected G⟩
  by_contra hf
  obtain ⟨p,q,r,_,_,hp,hq,hr,h1,h2,h3,_⟩ := obstruction G hm hf
  have f : ∀ t, Free n (n-m) t → t = u ∨ t = v :=
    fun t h => cover t ⟨h.1,h.2.1.trans hd,h.2.2⟩
  have := f p hp
  have := f q hq
  have := f r hr
  omega

end Erdos460.CompatibleTriples
#print axioms Erdos460.CompatibleTriples.rough_first
#print axioms Erdos460.CompatibleTriples.first_selected
#print axioms Erdos460.CompatibleTriples.obstruction
#print axioms Erdos460.CompatibleTriples.two_free
