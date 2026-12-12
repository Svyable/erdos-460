# Deficiency-regret potential

Parent #213 at e1d822df080b4bb90e04a8d30f087aa4aaa87387; exact CutSynergy blob bb59cd829fe8556b7956f19d49d65ec901ff68cd. Parent proof status is pending and must not transfer. New module rebuilds exact imports.

For a common upper bound M on signed owner-cut deficit D(U), define R(U)=M-D(U). Write S(U,V) for the weight of rows forced by U union V but neither alone. Parent's exact coupling identity gives R(U union V)+R(U intersect V)+S(U,V)=R(U)+R(V). Every term on the left is nonnegative. Therefore two epsilon-optimal cuts have split mass at most their combined regrets; exact maximizers form a union/intersection-closed family and no positive row becomes newly forced by joining two of them. The adapter uses complete actual Legal lists, not a selected blocker.

For an iterative union chain, the final union regret plus ALL intermediate intersection regrets plus ALL newly forced row mass equals the initial regret plus the sum of input regrets. This is a conserved potential, not a separate estimate on every pair of cuts. It rules out cumulative independent budget errors. The finite maximum is shown attained using explicit owner masks and congruence on the actual owner list, under the Covers condition. Physical global capacities additionally require a nodup owner inventory; the algebra remains valid for repeated list entries interpreted as repeated costs.

## Next flip
Obtain a family of near-maximal cuts from actual cofactor/deadline constraints with positive split demand larger than their combined regret. Alternatively, prove the maximal cut cannot support a high-reuse core by forcing a positive split row across two exact optimizers. Neither arithmetic construction is supplied. Exact maximum can be large; the identity does not prove the uniform deficiency bound on bounded-full-cost endpoints. No divergence/bounded subsequence claim.

Independent JS replay {"models":343,"cutpairs":21952,"chains":175616,"optimalPairs":463}. Abstract normalized positive/negative and empty-chain controls. These are abstract graph checks, not new actual endpoint statistics. 16 named Lean candidates; local Lean absent; exact-head CI pending. No upstream, merge or registry action.
