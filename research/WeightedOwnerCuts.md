# Actual-owner cuts and chronological cofactor debt — #460

**Scope:** new Lean source candidates and exact finite regressions; not an asymptotic proof, not a PURE receipt until exact-head CI. Stacked on PR #170 at deb2c3e28072df1039362bb48830a32bca002c7f. Preserve the strict anchored convention, actual positive acquisition offsets and the same bounded-cost endpoints. No Palomar action.

## 1. Exact finite cut obstruction

At a fixed n use exactly PR170's eligible rows r=(p,j), legal blocker labels Q_r, actual owner set B_r={tau(q):q in Q_r}, weights w_r=(u log Z/J)/p, and tariff c_b=X/(sqrt(log X)*b). Every B_r is nonempty under the written PR170 supply theorem; it is not replaced by a relaxed owner set. For U a set of actual owners, define

    F(U) = sum_{r : B_r subset U} w_r,
    K(U) = sum_{b in U} c_b,
    Delta = max_U (F(U)-K(U)).

The empty set has deficiency zero. For EVERY legal indivisible assignment, the excess over owners in U is at least F(U)-K(U). This is the scaled-integer theorem actual_owner_cut_lower, with explicit Legal and a certified forced-row selector. cut_partition bills one offset only once even if many prime labels live there. legal_owner_progression derives q | d-tau(q) from the actual ledger.

A positive linear Delta would falsify the proposed sublinear-excess bridge, NOT itself falsify #460. A bounded-cost endpoint sequence and the written linear demand supply are still needed for the original contradiction.

## 2. Exact fractional dual; do not erase indivisibility (written)

For a finite graph of nonnegative real masses with nonempty B_r, let D=sum_r w_r. Put capacity w_r from source to row, D on each legal row-owner edge, and c_b from owner to sink. The maximum flow is the maximum mass billable within the capacities. A minimum cut can be taken with owner set U on the source side and precisely its forced rows on that side: any crossing legal edge already costs D, so moving its row to the sink cannot increase the cut; including a forced row never increases it. The cut capacity is D-F(U)+K(U). Thus the minimum *fractional* excess is exactly Delta. The leftover flow can be routed to any legal owner, and truncating any fractional assignment at owner capacities proves the other direction.

For indivisible row assignment E_int one has

    Delta <= E_int <= Delta + sum_b M_b,
    M_b = max({w_r : b in B_r} union {0}).

Proof of the upper bound: take an optimum fractional assignment and express each row as fractions x_rb of a whole row. At every owner, sort adjacent rows by nonincreasing w_r and pack their x_rb into consecutive unit-length slots, splitting fractions only across slot boundaries. The row-to-slot fractional graph covers each row by total 1 and has slot loads at most 1. Hall gives an injective integral row-to-slot assignment. Its first slot at b contributes at most M_b; every later slot contributes at most the fractional weight in the previous full slot (all weights in the previous slot are at least the weight of any item touching the next). Summing, rounded load at b is at most its fractional load plus M_b. All chosen owners remain actual legal choices. Positive-part excess is 1-Lipschitz, proving the bound. This is a classical capacitated-flow and slot-rounding argument, not a claimed new general matching theorem.

The one row of weight 2 with two owners of capacity 1 has Delta=0 and E_int=1. The explicit Lean control indivisible_gap prevents promotion of fractional Hall to the original indivisible target. This abstract control does not claim realization by a greedy endpoint.

## 3. Chronological debt of a delayed acquired prime (new attack)

Let b=tau(p) be a genuine positive acquisition of p, n-b=p*c. For every integer k>=1 with k*p<b, d=b-k*p is a positive earlier hit and n-d=p*(c+k). Since p has not yet been acquired, delayed_predecessor forces a different earlier prime q dividing n-d. Coprimality gives q | c+k. Ledger synchrony implies q does not divide c: otherwise q would also be acquired at b. Furthermore tau(q)<d and q<=d-tau(q) by the actual owner progression.

This proves delayed_label_debt, and debt_repeat_gap proves that the same q reused at two such slots divides their index difference and is at most that difference. In a seed-free K-rough prior interval, any ks subset of the first K admissible slots owes distinct positive earlier labels (distinct_positive_debt). This is a strict chronological descent, not a count of phase classes. In particular a late owner cannot be treated as a free initial residue representative.

Important: these predecessor labels need NOT divide the original target cofactor. The new debt graph cannot be substituted for the legal graph in section 1. A successful analytic bridge must use the debt to bound actual incidence or the bounded-cost endpoint itself.

## 4. Exact wall and falsifiers

Under PR170's written supply, D(n) is Omega(X) on each sufficiently large endpoint. Under W(n)<=C the total tariff is o(X). A sufficient pointwise flip is both Delta(n)=o(X) and sum_b M_b(n)=o(X) on those SAME endpoints; a sharper integral rounding error is also admissible. In fact the full-owner cut has deficiency D(n)-sum_b c_b, so proving even the fractional cut estimate under bounded W would already contradict the supply. Rounding is not a way around that total-mass wall. The genuinely new arithmetic route is to exploit the shifted-cofactor debt for delayed labels in the middle-modulus band, prove weighted overlap control on the actual same-endpoint rows (or contradict bounded W directly), and retain all anchor/near-block hypotheses of PR170. No density-one estimate pays this bill.

Falsifiers: exact bounded-cost endpoint sequence; actual forced-owner subset with linear deficit; repeat-owner and shared-row controls; abstract fractional/integral gap; prior-cofactor roughness cannot be assumed for every delayed label. Do not extrapolate finite counts or confuse different labels with different owners.

## 5. Replay and evidence

Local exact Python replay (both normal and optimized) on n=2..900: 147729 actual debt incidences, 47756 nonempty rough families (255 multi-slot), 70832 actual owner progressions, 17052 weighted cuts, 1708 shared assignments. Small thresholds and at most eight rows per cut are regression controls, not the asymptotic G(n,P) supply. Dedicated CI compiles the actual parent modules and all ten new declarations, with warning-as-error and named standard-axiom allowlist. Local Lean is unavailable in this session; no exact-head CI or axioms receipt claimed here. AI-assisted; no external or registry submission.
