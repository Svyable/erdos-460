# Local moment-to-greedy bridge and the full-period barrier

Stacked on certified PR #258 head fc6019d3dcf8694dc7a46890b4f77acd7048b76d (14 named audits passed in run 49177087884). This new branch must be replayed; no inherited proof status.

Fix offsets L..U with 0<L<=U. For actual endpoints n>U, C(n) counts offsets a in that shell for which n-a has no divisor q with 2<=q<=a. This is exactly the full live-prime rough condition. Reverse the offset order i=U-a. Then C(n+1)<=C(n)+1, as proved in the parent cone package for nested allowed sets. Every such rough offset is genuinely selected in the anchored greedy scan: a common divisor with any earlier n-b would divide a-b<=a. No weighted optimum replaces the scan.

## Forward bridge: actual finite moments
On any actual endpoint interval I=[n0,n0+N), define S=sum_a #{n in I: a rough at n} and J=sum_{a<b} #{n in I: a,b both rough at n}. The exact defect is E_k=N*k(k+1)-2k*S+2J. This is obtained by expanding the square of the sum of the actual indicator variables. No CRT-period normalization or averaging over a different endpoint population is used.
For integer k and nonnegative integer r, if 3E_k<r(r+1)(r+2), every n in [n0,n0+N-r) has C(n)>k-r, and hence the same actual greedy shell contains at least k-r+1 selected offsets. For a positive target m=k-r+1, its reciprocal contribution is at least m/U. Proof: C(z)<=k-r forces C(z+i)<=k-r+i for 0<=i<=r. Summing the nonnegative consecutive-root defect over this segment yields r(r+1)(r+2)/3. The right margin of r endpoints is essential; no wraparound is assumed.

## Backward bridge: exact barrier
The existing ZeroResidue module already identifies the zero wheel residue. Extend to the whole plateau: if P is the full prime wheel through U, P>U, and 0<=r<=L-2, then at n=P+r every offset a in [L,U] is nonrough because some prime p|a-r satisfies p<=a and p|P. Thus at least L-1 consecutive residues are zero. More generally every residue fiber modulo M|P with M<L contains an actual zero: choose n=P+r for the canonical r<M. The full-period zero-free criterion, even with small-divisor conditioning, cannot establish uniform shell survival. This does not rule out the localized certificate in the actual square-height shell.
FactorCover expresses the exact finite divisor property needed by the Lean plateau statement; the squarefree prime wheel satisfies it by existence of a prime divisor of each integer d>=2.

## Executed checks (local Python; replay in CI)
76,180 exhaustive finite low-cone tests; 364 plateau positions and 963 small-modulus residue-fiber zeros. On 98 actual square shells D^2<n<=(D+1)^2, D=3..100, offsets floor(D/2)+1..D, 79 had positive minimum rough count. The local cone certified two entire shells (D=16,19, both count>=1) over 44,198 candidate thresholds with a genuine right margin; 41,650 pair-count identities checked. No false positives. This is deliberately not a claimed uniform bound.
Exact remaining wall: derive interval-specific lower bounds on S and upper bounds on J (or exact cancellation) that yield a divergent sum of positive m/U at the SAME endpoints with all live primes included. Global-period signed covariance cannot by itself do this. Literature priority not established. No parent conjecture resolution, registry submission, or merge.
