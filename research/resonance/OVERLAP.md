# Falsifier for unrestricted composite integer sieves

Take Q={6,10,15}, period 30, and A={n mod 30: none of 6,10,15 divides n}.
The three moduli are pairwise nondividing, so deleting redundant divisibility
constraints does not remove the issue. There are 22 allowed residues. The
actual cyclic intersection sizes |A intersect (A+d)| for d=1,...,6 are
14,16,16,16,16,19, with sum 97. Consequently the normalized signed prefix is

    30*97/(22*22) - 6 = 3/242 > 0.

This falsifies the nonpositive signed-prefix property for actual overlapping
composite residue constraints, not the LCM product theorem (which describes
a different product-assignment model). It also precludes any representation
of this actual normalized kernel as a valid positive normalized divisor
mixture. Kernel computation in OverlapCounterexample.lean is scheduled in
the scoped audit before the longer candidate modules.

Independent exact Python verification computed the explicit residue set and
joint counts, and a bounded search found this example. Mathematical priority
is not claimed. Prime wheel constraints in #460 are pairwise coprime and are
not refuted by this example.
