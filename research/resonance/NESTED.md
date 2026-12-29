# Nested residue-count transport

The actual finite product assignment space is represented by literal nested sums, each residue ranging from 0 to q-1. For nested active sets A⊆B, let P be the product of all moduli, S_i and S_j be the actual numbers of surviving assignments, J_ij the joint count, and M_A the product of (q-1)^2 over the earlier active set. Then

    P * J_ij * M_A = S_i * S_j * K_A(j-i),

where K_A is the denominator-cleared product of the canonical one-forbidden-residue kernels. This identity is exact, and it is proved locally by counting residues, then globally by induction. For coprime moduli, the signed weighted defect theorem gives

    P * sum_t b_t J_{i,i+t+1} <= S_i * sum_t b_t S_{i+t+1}

provided the effective weights b_t S_{i+t+1} decrease to a nonnegative terminal value and every later activation contains the earlier activation. This is a row-level covariance inequality in the actual Cartesian product space; the CRT bijection to an integer residue and the total variance/greedy endpoint transfer remain separate.

Exact independent Python test: 8645 nested-activation identities on complete integer residue periods, for the coprime lists (), (2), (3), (4), (2,3), (3,4), (2,5), (2,3,5), (3,4,5), with 0<=i<10 and i<j<15 and every nested pair of masks. No failures. Noncoprime counterexample: for (2,4) avoiding residue zero in each, actual proportion is 1/2, not 3/8. The product-space theorem must not be promoted to an integer CRT theorem without the bijection or an alternative overlap analysis.
