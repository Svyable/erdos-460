# Can a blocker record carry independent information across scales?

We use the [impossible algorithm test](https://github.com/Svyable/500/blob/3854033ef8395ce93575598fe06ea7001e260de9/docs/SVYABLE-LEAN-PLAYBOOK.md#the-impossible-algorithm) for Erdős #460(iii). The target is `Erdos460.ProblemSpec.RoughDiverges true`. **Pointwise divergence remains open here.**

## Three experiments

1. Fix a prefix. How freely can an adversary change the unseen residues? In [Recovery.lean](Recovery.lean), `sameWord_iff` and `realize_word` characterize all compatible choices by separate constraints on each prime. For every horizon $D\le K^2$, `prescribe` realizes any set of at most $K$ primes in $(K,D]$ as exactly the rough offsets other than 1, at arbitrarily late endpoints with fixed zero residues at every prime through $K$. In particular an entire next dyadic band of prime decisions can vary. [Hidden residues](HIDDEN-RESIDUES.md) gives a stronger written construction in a bounded range with simultaneous control of nearby endpoints.
2. Bound the endpoints. Does one band already identify the endpoint? `visible_product` gives a simple labelled decoder. Even without labels, `edge_sound` and `separate_band` separate candidates using only blocked offsets and the absolute positions of their parents. The key step `unit_progression` uses at most $2^{\omega(M)}$ complex exponential modes. See [Edge decoder](EDGE-DECODER.md) for the asymptotics. Even perfect recovery this way cannot be charged repeatedly as independent input.
3. Fix the endpoint, choose a fresh unknown shift and probe only rough offsets. [Shift probes](SHIFT-PROBES.md) proves a pointwise comparison between the harmonic mass and a decoding score. The direction needed to force mass starts with `sparse_charge` and `packet_bound`. The finite score uses $k+1$ as the heavy-word threshold. Each packet must use a full dyadic band and distinguish at least half of the shifts with one common probe set. The remaining premise of `rough_of_decoding` demands arbitrarily large combined scores at **every** sufficiently late endpoint.

## Verification boundary

[The workflow](../../.github/workflows/cross-scale.yml) builds the existing ProblemSpec, checks the new Lean module with warnings fatal, replays the module and audits its public theorem dependencies. The Markdown asymptotics, the probabilistic construction of probes and the analytic Jacobsthal bound are separate written arguments. No proof of the remaining premise is supplied.
