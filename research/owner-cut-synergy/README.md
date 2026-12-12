# Actual owner cut coupling

Parent #207 exact head b640ffac1fcdbb610777de90ce85519a523fd729; source blob pins [["AcquisitionFixedPoint","8f72fe48981c6466fd41659726ad9fea33f56ea1"],["SeedRetirement","9d75bc4bc9282acefff5fa243ea87c29263f85be"],["OwnerCuts","aab46684351c66000e2b2bab5d1a4806e0fdbb06"]]. Uses the existing OwnerCuts.Legal and actual acquisition ledger. No proof status transfers from unrelated modules.

## Written finite theorem (Lean candidate)
Given a complete legal-label list for every row, F(U) comprises rows whose every legal label has actual owner in U. Write D(U)=w(F(U))-c(U) using signed integer deficits and one global owner capacity list (nodup and containing all actual owners when interpreted physically). Define S(U,V) to be rows forced by the union but by neither side separately. Then

 D(U union V)+D(U intersect V)=D(U)+D(V)+w(S(U,V)).

The forced meet is the intersection of forced rows, and the forced join contains their union plus exactly S. Capacities satisfy the modular identity. This is an exact coupling term, not a new analytic estimate or general max-flow theorem. In particular, independent nonpositive singleton deficits do not imply the union is nonpositive. Truncating signed deficits before the identity is invalid.

## Actual bridge
actual_forced_iff uses the complete membership equivalence with Legal; no chosen-label underapproximation. actual_complete_cut_lower transports it to the parent's existing indivisible actual_owner_cut_lower. It does not claim fractional-to-integer equality. The genuine n=35 anchored history [0,1,2,4,6,12,16,22,34] has hit 5, row (5,1), cofactor 6 and exactly legal labels 2 and 3 with owners 1 and 2. The code proposes explicit Lean owner and completeness certificates. The separate mass-three, capacity-one example is a normalized abstract price illustration; it is not a claim about #170's real normalization at n=35.

## Hypothesis ledger / next flip
Crossed in written proof: same endpoint, fixed owner map, complete legal lists, actual forced selector, signed mass conservation. Requires complete lists (dropping legal neighbors overstates forced load), one global owner budget, and no duplicate physical owner vertices. The formal identity is true even for lists with multiplicities interpreted as repeated capacity; the actual cut adapter separately requires Nodup. Not crossed: uniform small weighted cut deficiency on bounded-full-cost endpoints, #170 written supply and sieve estimates, actual scale-normalized split-row bound. Next flip: control union interaction mass through simultaneous acquisition/deadline constraints; cannot optimize independent blocks with fresh capacities.

Independent JS replay {"abstract":21952,"coupled":3744,"actual":6724,"split":319,"first":{"n":35,"a":5,"p":5,"j":1,"qs":[2,3],"bs":[1,2],"owners":[0,1,2,4,6,12,16,22,34]}}. Empty/equal-cut and genuine split controls. No local Lean binary; exact-head CI pending. No external submission or merge.

## Direct global-excess adapter
The follow-up identifies capMass with sumBy over the actual filtered owner list, proves filter monotonicity, and transfers the signed identity to a lower bound for the global excess of EVERY legal indivisible assignment. This additionally requires the full owner inventory to be nodup and to contain the owner of every legal label. The exact expression D(U)+D(V)+w(S)-D(U intersect V) is bounded by that same assignment's global excess. No independent per-cut capacity. The audit now has 18 named declarations; this remains a candidate pending the new exact-head run.
