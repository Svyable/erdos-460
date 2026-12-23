# Actual simultaneous owner delay: a quadratic-residue packet

**FALSIFIER of uniform height-free owner pricing, not of Erdős 460.**

In the exact anchored chronological greedy process, let tau_n(p) be
the unique acquisition offset of prime p (the canonical owner in
AcquisitionFixedPoint.lean). For every k there is a fixed packet P
of k distinct primes such that

    for every K there exists n such that for every p in P,
    p ≤ n and K*p < tau_n(p) ≤ n-p.

Thus even on actual greedy histories, there can be arbitrarily many
prime labels with simultaneously arbitrarily large ratio of actual owner
offset to prime label. The owner genuinely exists, not the sentinel.

## Book spine

Call a finite prime set P a packet if all primes exceed 3, every
q in P is a square modulo every p in P (including q=p), and 2 is
a nonsquare modulo each p.

1. **Grow P without changing its old labels.** Given P, set M=prod(P).
   By Dirichlet choose a prime p>M+4 in the coprime progression
   1+4M mod 8M. Since M is odd, p≡5 mod 8 and p≡1 mod each old q.
   Quadratic reciprocity yields that q is a square mod p; 2 is a nonsquare
   mod p. Hence inserting p gives another packet. Induct on cardinality.
   Both Dirichlet and reciprocity come from Mathlib.
2. **One CRT endpoint for all labels.** Given a cutoff B, impose
   n≡3 mod p for every p∈P; n≡1 mod q for every prime q≤B outside P.
   CRT, followed by a large multiple of the common modulus, gives
   n>B and n≥p for all targets.
3. **Offset one rejects every early target.** It is truly selected
   (consecutive integers are coprime). If p∈P divides n-a and a≤B,
   then a≥3 and a−1≡2 mod p. If every prime factor of a−1 lay in P,
   multiplicativity would make a−1 a square mod p, contradiction.
   Therefore a−1 has a prime factor q outside P. It satisfies q≤B,
   so q divides n−1 and n−a. The true prior selected offset one
   blocks offset a. This works for every early hit of every target.
4. **No dummy owners.** The existing actual acquisition theorem
   places each owner at or before n−p. Thus every target owner lies
   strictly beyond B. Pick B=K·sum(P), simultaneously for all targets.

This falsifies the universal inequality 1/p ≤ K/tau_n(p) (equivalently
tau_n(p) ≤ Kp) even in the actual, rather than abstract, greedy model.
Earlier PR #337 had a single-rail count/weight and abstract label-price
obstruction. This uses quadratic reciprocity to retain a fixed packet
while the delay tends to infinity. It also complements the earlier
CRT first-hit obstructions (#113, #141); no historical priority claim.

**Limit of the result.** No useful upper bound relating the CRT modulus
to B is proved here. The rejected offsets are not asserted to be rough:
a small prime factor of a−1 can block them. Nor are complete tails
controlled. Neither (i) nor (iii) is solved or refuted. This invalidates
only a height-free uniform label-to-actual-owner conversion.

## Lean endpoints

- `Erdos460.ActualPacketDelay.delay_packet`: exact CRT and actual
  owner bridge on the unchanged `research.AcquisitionFixedPoint`.
- `packet_card_exists`, `arbitrarily_large_delayed_packet`,
  `actual_owner_ratio_packets`, `no_uniform_actual_owner_ratio`.
- `concrete_packet`: {5,29,109}, with all square certificates checked.
- `seven_not_packet`: 2 is a square mod 7, so p=7 fails this mechanism's
  packet premise. This is not a claim that every delay construction at
  7 fails.

AI-assisted. Exact Lean 4.36.0 / Mathlib fc4f59e. Independent direct-gcd
controls exercise cutoffs through 2000, including 488 rejected target
hits at B=2000 with a single 843-digit endpoint. No finite-tail or apex
inference is made.
