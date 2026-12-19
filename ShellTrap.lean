import ChowlaAdapter

/-! Written factorial-shell falsifier; kernel replay pending.
This rules out unrestricted positive growing-shell mass, not RoughDiverges.
Replay: lake env lean -DwarningAsError=true ShellTrap.lean
-/

namespace Erdos460.ShellTrap

theorem factorial_shell_empty
    (A a : ℕ)
    (hA : 2 ≤ A)
    (ha : A ≤ a)
    (hb : a < 2 * A)
    (hn : a < (2 * A).factorial) :
    (2 * A).factorial - a ∉
      Erdos460.roughSet ((2 * A).factorial) := by
  have ha0 : 0 < a := by omega
  have had : a ∣ (2 * A).factorial :=
    Nat.dvd_factorial ha0 (by omega)
  obtain ⟨p, hp, hd⟩ :=
    Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  exact ChowlaAdapter.small_factor_excludes
    _ a p ha0 hn hp
    (Nat.dvd_sub (dvd_trans hd had) hd)
    (Nat.le_of_dvd ha0 hd)

end Erdos460.ShellTrap

#print axioms Erdos460.ShellTrap.factorial_shell_empty
