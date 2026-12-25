# Prefix-conditioned proper charging (Erdős 460(ii))

**WRITTEN + exact finite arithmetic; Lean transport candidate.** The #347
uniform all-admissible certificate is retained, and this is a stricter
consumer for the actual greedy scan. No resolution of (i)/(iii), no claim
about the true mean, no main merge or registration. Frozen base
9704788dc083e48a3a43526cc237a4c5ea663cc0.

## Five linked steps

1. A selected proper translate m=n-a with least prime p has a>=p. If
   r=n mod p was selected, including r=0 exactly in the anchored model,
   then p divides both n-r and n-a, contradiction. Thus eligibility
   mask E_p(n) says r is NOT selected at prefix r.
2. For n>p, all prefix decisions through r<p depend only on n mod M_p,
   where M_p=product of primes <=p. Indeed potential collision between
   offsets x>y is gcd(n-x,x-y)>1; each prime divisor of x-y is <p.
   The unconditional offset-one rule and initial-zero convention are
   retained. Thus E_p is an exact finite residue mask (necessary, not
   sufficient for a proper owner).
3. For each fixed p and integer L>=p, split proper owner into near a<L
   and far a>=L. The far charge is at most 1/L per eligible endpoint,
   never per excluded endpoint. Near d in [p,L) is charged to m with
   minFac(m)=p and E_p(m+d). The mask depends only on m mod M_p.
   Let e_p=|E_p|, c_p(d)=#{m mod M_p:p|m, gcd(m,M_p/p)=1, E_p(m+d)}.
   Each residue occurs at most N/M_p+1 times for m<=N or n<=N.
   Therefore normalized row bound is
   e_p/(M_p L) + sum_{p<=d<L} c_p(d)/(M_p d) + O_p,L(1/N).
   All terms are rational and all cutoffs fixed.
4. For other primes keep #347's mixed cutoff unchanged. For any
   epsilon>0 choose J large enough that Y=bandBase(J+1)>13 and
   finiteTail_le <= epsilon; the headError(Y)/N tends to zero.
   The proof of mixedLedger_le_of_cap bounds the actual mixed ledger
   (before applying cutoffLedger_minimum) by the same head and tail
   estimates. The sharper limitingPrefix cap is 379/200. Remove the
   six original limiting rows at p=2,3,5,7,11,13 and insert the masked
   rows. For the six original head rows, exact CRT counts give density
   c_p/M_p, so their fixed-cutoff limiting costs exist. The residual
   original head/tail is bounded by 379/200 minus the six original
   limiting rows, plus arbitrarily small epsilon. This is a fixed
   finite replacement, not an exchange of infinity and optimization.
5. Exact rational calculation:
   Anchored: 53834991987482780255177546971411/56636495082945700725131777448000 = 0.9505353731483553 < 0.96.
   Unanchored: 39275105615169657542647061393/30190029361911354331093698000 = 1.3009296925269078 < 1.31.
   Hence eventually the actual normalized prefix means are <=24/25
   anchored and <=131/100 unanchored, as written. Markov then gives
   at least 4% of anchored endpoints with properSum <=1 (for all
   sufficiently large N), and arbitrarily late values <=1. The exact
   limsup certificate is the rational bound above, not the actual
   mean, and it is not a lower bound. The analytic transfer and wheel
   enumeration are not yet Lean-proved.

## Controls
The independent Python checker derives all mask counts and rational
charges, and tests the modular prefix model against the literal scan for
n<=1000 and six primes. Mutation: dropping greedy prefix spending restores
these charges; dropping initial zero permits p=2 proper at n=6.
The actual #347 sources and prior registration remain untouched.
