/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 460

*References:*
- [erdosproblems.com/460](https://www.erdosproblems.com/460)
- [Er77c] listed on the problem page as p. 64.
- [ErGr80] listed on the problem page as p. 91.

The bibliographic details of [Er77c] and [ErGr80] are to be copied from the problem page's
reference list before submission; they are deliberately not filled in here.
-/

@[expose] public section

open Filter

namespace Erdos460

/-- The positions `a_i ≤ t` chosen by the greedy rule for `n`, scanning candidates upwards.

With `includeZero = true` this is the main formulation: `a₀ = 0`, `a₁ = 1`, and each later `a_k`
is the least integer above `a_{k-1}` with `(n - a_k, n - a_i) = 1` for all `0 ≤ i < k`.
With `includeZero = false` it is the variant of [ErGr80], which omits the test against `a₀`. -/
def greedyUpTo (includeZero : Bool) (n : ℕ) : ℕ → Finset ℕ
  | 0 => if includeZero then {0} else ∅
  | t + 1 =>
    if t + 1 = 1 ∨ ∀ b ∈ greedyUpTo includeZero n t, Nat.Coprime (n - (t + 1)) (n - b) then
      insert (t + 1) (greedyUpTo includeZero n t)
    else greedyUpTo includeZero n t

/-- The terms `0 < a_i < n` of the greedy sequence. Only candidates below `n` matter, and the
scan visits them in increasing order. -/
def terms (includeZero : Bool) (n : ℕ) : Finset ℕ :=
  (greedyUpTo includeZero n (n - 1)).filter fun a ↦ 0 < a ∧ a < n

/-- `a` is *proper* for `n` if `n - a` is divisible by some prime `p ≤ a`. -/
def Proper (n a : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≤ a ∧ p ∣ n - a

open Classical in
/-- The sum of `1 / a_i` over `0 < a_i < n`. -/
noncomputable def total (includeZero : Bool) (n : ℕ) : ℝ :=
  ∑ a ∈ terms includeZero n, (1 : ℝ) / a

open Classical in
/-- The same sum restricted to the proper terms. -/
noncomputable def properSum (includeZero : Bool) (n : ℕ) : ℝ :=
  ∑ a ∈ (terms includeZero n).filter (Proper n), (1 : ℝ) / a

open Classical in
/-- The same sum restricted to the terms that are not proper. -/
noncomputable def roughSum (includeZero : Bool) (n : ℕ) : ℝ :=
  ∑ a ∈ (terms includeZero n).filter (fun a ↦ ¬ Proper n a), (1 : ℝ) / a

/-- The proper and non-proper sums add up to the total. -/
@[category API, AMS 11]
theorem properSum_add_roughSum (includeZero : Bool) (n : ℕ) :
    properSum includeZero n + roughSum includeZero n = total includeZero n := by
  classical
  unfold properSum roughSum total
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- For `n = 6` the main scan keeps `1` and `5`. -/
@[category test, AMS 11]
theorem terms_true_six : terms true 6 = {1, 5} := by decide

/-- For `n = 6` the variant without the test against `a₀` keeps `1, 2, 3, 5`. -/
@[category test, AMS 11]
theorem terms_false_six : terms false 6 = {1, 2, 3, 5} := by decide

/--
Let $a_0=0$ and $a_1=1$, and in general define $a_k$ to be the least integer $>a_{k-1}$ for which
$(n-a_k,n-a_i)=1$ for all $0\leq i<k$. Does
$$\sum_{0<a_i< n}\frac{1}{a_i}\to \infty$$
as $n\to \infty$?
-/
@[category research open, question, AMS 11]
theorem erdos_460.parts.i : Tendsto (total true) atTop atTop := by
  sorry

/-- What if the sum is restricted to those $i$ such that $n-a_i$ is divisible by some prime
$\leq a_i$? -/
@[category research open, question, AMS 11]
theorem erdos_460.parts.ii : Tendsto (properSum true) atTop atTop := by
  sorry

/-- What if the sum is restricted to the complement of those $i$, that is, the $i$ such that
$n-a_i$ has no prime divisor $\leq a_i$? -/
@[category research open, question, AMS 11]
theorem erdos_460.parts.iii : Tendsto (roughSum true) atTop atTop := by
  sorry

/-- The formulation in [ErGr80] has $a_0=n$ instead of $a_0=0$ and $1\leq i<k$ instead of
$0\leq i<k$, so the gcd test against $a_0$ is dropped. Does the sum
$\sum_{0<a_i<n}1/a_i$ still tend to infinity? -/
@[category research open, question, AMS 11]
theorem erdos_460.variants.erdos_graham : Tendsto (total false) atTop atTop := by
  sorry

end Erdos460

#print axioms Erdos460.properSum_add_roughSum
#print axioms Erdos460.terms_true_six
#print axioms Erdos460.terms_false_six
