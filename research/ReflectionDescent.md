# Reflection descent for the truncated greedy problem

Research note, 2026-12-07. Motivated by the uploaded Critical Amnesia Theorem (mirror-pair closure does not imply individual rigidity). The results below are elementary written deductions, not a proof of full divergence or a claim of novelty. No RH/GRH input is used.

## Setup

Fix n>=2 and a convention. Scan positive offsets 1,...,n-1, accepting a if n-a is coprime to every earlier accepted translate; optionally include offset 0 as an initial seed. Let G denote selected offsets including the seed if present. Every rejected positive offset a has a witness prime p dividing n-a and n-b for some b in G with b<a. Each prime p<n has a unique owner b_p in G: existence follows by scanning a=n-p (either accepted or rejected by a witness dividing p); uniqueness follows from pairwise coprimality. In particular p divides a-b_p whenever p divides n-a.

## 1. Reflection descent

If a is rejected with witness owner b and b<a<2b, put c=2b-a. Then 0<c<b and p divides n-c, since n-c=2(n-b)-(n-a). The offset c cannot have been selected (it would share p with b). Thus c has a witness owner d<c, and its witness prime q is different from p. Indeed q cannot have owner b, since b>c. Repeat at c if its chosen owner d satisfies c<2d. Both the positive offsets and witness owners strictly decrease; no witness prime can recur because its owner is unique. The process terminates at a rejected offset t with witness owner e<=t/2 (possibly the initial zero). This argument is independent of any arbitrary witness tie-breaking rule.

This is an oriented version of the mirror identity: p divides n-(b+h) iff p divides n-(b-h), but greedy admissibility at the two reflected offsets is not symmetric. The earlier reflected offset must have a different, earlier obstruction.

## 2. Strict prime descent

For each p<n let r_p be the least positive offset with p dividing n-r_p (so 1<=r_p<=p, and r_p=p when p divides n). If the optional seed owns p, classify it as a root. Otherwise b_p>=r_p. Call p early if b_p=r_p, and delayed if b_p>r_p. For delayed p, r_p is rejected: selection of r_p would contradict uniqueness of b_p. Choose any witness q with owner d<r_p. Then q divides r_p-d, so q<=r_p-d<=p. Equality q=p is impossible because its owner is b_p>r_p. Hence q<p and d<b_p.

Choosing the smallest witness prime for each delayed p defines a directed forest on primes p<n, with an edge p->q. Each delayed prime has one parent, both prime and owner strictly decrease on edges, and roots are early or seed-owned primes. This is a deterministic reduction for *all* n and both conventions. A root need not correspond to a rough selected offset: being the earliest residue for one prime does not exclude a smaller prime factor of its translate.

## 3. Exact forward/backward reflection budget

For a positive selected b and p dividing n-b, set
L_p(D)=floor((b-1)/p), R_p(D)=floor((D-b)/p)
for b<=D<n. Every valid earlier/later point b±kp, k>=1, is rejected. Pairing k<=min(L_p,R_p) gives exactly matched incidences, and the signed incidence difference is R_p-L_p. With reciprocal weights the matched earlier incidence is heavier:
1/(b-kp)-1/(b+kp)=2kp/(b^2-k^2 p^2)>0.
These are incidence counts, not counts of distinct rejected offsets. A single rejected offset a can be charged at most omega(n-a) times, since each prime has a unique owner. The seed b=0 has only forward incidences and must be accounted for separately.

For a rejected a define F(a) and B(a) as the number of its prime factors with earlier and later owners, respectively. Every prime factor has an owner, no owner equals a, and F(a)>=1. Thus F(a)+B(a)=omega(n-a). For a selected a every prime factor has owner a, and F(a)=B(a)=0. This is an exact pointwise identity, not an average estimate.

## 4. Proof obligations

This note complements rather than replaces PrimeReservationAndLocalObstruction.md. The forest may make it possible to control propagation of blocked offsets and to compare orientation-sensitive weights with the existing rough/proper decomposition. The new reduction alone provides no uniform estimate of root-fiber mass or of the harmonic weights of selected offsets. In particular, the known fixed-prefix suppression examples prohibit claiming an increasing n-uniform lower bound using only fixed prefixes. Seed-owned primes can absorb large forward mass. A next test is to measure root-fiber mass, depth, and seed contributions at adversarial progression inputs and derive a cutoff-dependent inequality; a finite computation would not establish divergence. An exact Lean audit and a prior-art search remain pending.

Status: written proof of the elementary reflection and prime-descent lemmas only; no external submission and no full Erdős #460 resolution.
