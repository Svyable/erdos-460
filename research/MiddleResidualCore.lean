/- First-principles Nat arithmetic, with a common denominator for
   rational masses. Does not certify the actual prime-incidence scan. -/
namespace MiddleResidual

def excess (f c : Nat) : Nat := f-c

theorem slack_identity (f x c : Nat) :
    excess (f+x) c - excess f c = excess x (c-f) := by
  unfold excess
  omega

theorem zero_increment_iff (f x c : Nat) :
    excess (f+x) c = excess f c ↔ x = 0 ∨ f+x ≤ c := by
  unfold excess
  omega

theorem shared_slack_lower (x y c : Nat) :
    excess x c + excess y c ≤ excess (x+y) c := by
  unfold excess
  omega

theorem coupled_affordable_fails :
    excess 6 10 = 0 ∧ excess (6+6) 10 = 2 := by decide

theorem distinct_prime_control :
    excess 247 2470 = 0 ∧ excess 320 247 = 73 := by decide

#print axioms slack_identity
#print axioms zero_increment_iff
#print axioms shared_slack_lower
#print axioms coupled_affordable_fails
#print axioms distinct_prime_control
end MiddleResidual
