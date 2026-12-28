# All sifted multipliers at once

Fix a power denominator D and positive mass threshold η. The endpoints
n supporting any sifted LocalLink forest with nonroot mass at least η
have natural density zero (heavy_density_zero). The forest, height and
all witnesses may vary with n. There is no bound on root count, weight
or common factors. Only children admitting a direct link to a root or
the endpoint have to pass the sieve.

## Reverse the order of counting

Fix a child m. Write t=m+kp for its parent and b=n−t for the residual.
For a band B^j ≤ k < B^(j+1), the bit inequality implies

    2 max(1,b) floor(log₂ m) (j+1) ≤ p floor(log₂ p).

At fixed p,k the largest residual pays for the number of endpoints,
including b=0. Each costs at most 1/(B^j p). There are at most B^(j+1)
multipliers. Crucially, all their labels divide the same m. The sum
of the bit lengths rounded down is at most floor(log₂ m). Thus the
total charge to m in this band is at most B/(j+1).

Choose B=2^(u+D+1) using the translated sieve exponent u. Exclude child
ages below 2 B^(L²). This exclusion holds automatically for all large
n by link_age. In band j every used child avoids primes through 2^s
with s=max(L²,j). Among m through N the sieve then gives at most cN/s
choices. The product of the two savings sums by

    1/(s(j+1)) ≤ 4/(L+j) − 4/(L+j+1).

This gives an arbitrarily small mean for the direct generation.
Later generations cost at most half of all nonroot weight by local_row.
The finitely many initial endpoints disappear after division by N.

## Scope

For k=2 this excludes positive-density occurrence even if all witnesses
are chosen after n. It also treats every other multiplier simultaneously.
A sequence of arbitrarily rare endpoints could still support packets.
The estimate neither proves pointwise vanishing nor bounds all actual
rejections. In particular it cannot be inserted as a proof of divergence.
