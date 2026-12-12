# Erdős #460: dynamic prime-column acquisition and cost

Base commit: cc88a2088a3b72bfcec788240cf7b261b29d0d46.
Branch: research/dynamic-prime-column-20261212.
Lean 4.36.0 (core only, no Mathlib).

## New certified bridge

The previous cross-prime resonance attack introduced BlockerComplete,
an externally supplied list of all actual blockers. It remained unproved
in the most useful configurations. This module replaces that assumption
with a **direct consequence of the greedy history** whenever every
candidate in a p-hit prefix is rejected.

1. Residue.lean: prime_owner_residue_column and
   prime_owner_earlier_index prove every owner c of factor p satisfies
   c=r+j*p with r=n%p; if c is before hit r+i*p, then j<i.
   Therefore if the first L p-hits are all rejected, no p-owner
   exists prior to those hits, including the seed at offset 0.
2. DynamicCharge.lean: each genuinely rejected p-hit must have an
   earlier selected owner of an atomic factor q≠p. This follows
   from the exact chronological prime-rejection proof; no synthetic
   prime assignment and no independent-CRT assumption.
3. OffPrimeRough is an explicit, ARITHMETIC restriction: for all
   i<L, every atomic factor q≠p of n-(r+i*p) is ≥L and does not
   divide n. It is a local sieve hypothesis, not an assertion of
   greedy acceptance.
4. Mass.lean constructs one actual distinct blocker q for EACH
   rejected p-hit. If q occurred at two hits i<j, it would divide
   j-i by cross-prime congruence, impossible since q≥L and j-i<L.
   Therefore the L factors are pairwise coprime. By the q∤n
   condition their genuine selected owners are nonzero.
5. The earlier multiplicative factor capacity theorem finally yields
   the new exact same-endpoint inequality:

     if all p-hits r+i*p, 0≤i<L, are rejected, and
     n < L^(R+1), then

       Σ_{i<L} floor(K/(r+i*p))
           ≤ R * scaledWeight(K,Anchored n).

   The theorem all_rejected_hits_pay_actual_cost is proved in Lean.
   dynamic_cost_deficit_forces_p_acquisition formalizes the strict
   contrapositive. Neither statement uses BlockerComplete.

This is a new finite formal mechanism relative to the prior branches,
not a claimed unconditional resolution or independently verified
historical novelty. In particular the new cost inequality is only
useful when OffPrimeRough and a sufficient cost excess can be
established on the SAME input n.

## Falsification and limits

An independent exact Python scan tests n=5..240, all prime p≤65,
and p-hit prefixes L≤10. It checks actual owner uniqueness,
the exact residue-column condition and selected/rejected history.
Of 6290 all-rejected hit prefixes examined, 1473 satisfy the
off-prime roughness restriction; 462 satisfy a tested nonempty
multiplicative height regime and pass the charge bound.
Real multihit examples are found, so the lemma is not only vacuous.

It does NOT establish an unbounded family of useful deficits,
T(d²<n) divergence, or a uniformly bounded full-weight subsequence.
The remaining analytical wall is the number and interaction of
small off-prime factors q<L and anchor-owned q|n, which are
excluded by OffPrimeRough but can obstruct many hits in general.

## Reproduce

    bash research/dynamic-prime-column/check.sh
    python3 research/dynamic-prime-column/replay.py

Every dependency is rebuilt into a clean temporary OLean
directory. -DwarningAsError=true; zero sorry/admit/custom axioms.
#print axioms shows only propext, Classical.choice and Quot.sound.
The independent replay refuses execution with Python -O.
