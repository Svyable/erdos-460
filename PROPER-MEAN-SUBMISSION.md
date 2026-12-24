# Actual Cesàro mean of the Erdős 460 proper-only sum

Publication candidate; not a new resolution of parts (i) or (iii), nor an improvement to the existing zero-liminf result.

Let S_b(n) be the proper-only portion of the reciprocal sum of the literal FC greedy selection, with b indicating whether zero is initially selected. The theorem proves existence of a finite real limit of (1/N) Σ_{n=1}^N S_b(n), for both b. The limit is at most 19/10 for either convention, and at most 7/5 for the anchored convention b=true.

Mechanism: each finite-offset truncation is eventually periodic, and the tail is uniformly negligible in arithmetic mean by the optimized least-prime charging ledger. In the anchored case the prime-2 owner is already spent, removing its far charge N/2. These are upper bounds, not evaluations of the true means.

Source proof: commit be13bc44482d3c1afeb64d6da59bac9f2c49377f, exact source replay [51684623806](https://github.com/Svyable/erdos-460/actions/runs/51684623806). Definitions are verbatim FC (revision a84bc00d47c5d147f24ff94f59c32c1509ceb188; Apache-2.0). Credit the FC authors for the formulation, and Chojecki and xiao-qiu-qiu for related greedy reciprocal-sum work, including the zero-liminf/oscillation result. No first-proof claim for existing part-(ii) results. Novelty of mean existence is provisional pending wider literature review.

This submission-only branch uses the exact Mathlib pin of the source proof, at the repository root. It is not intended to merge into main. Existing 42/84 registration is untouched. Submit only after the dedicated Comparator run succeeds at the final pin.
