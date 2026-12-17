# References and scope of the literature search

## Primary comparisons

1. A. Gyárfás, A. Sebő and N. Trotignon (2012), [The chromatic gap and its extremes](https://doi.org/10.1016/j.jctb.2012.06.001), JCTB 102, 1155–1178. [Journal text](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/jctb12gap.pdf) · [Preprint](https://arxiv.org/abs/1108.3444). See the introductory definition on p. 1158 and Conjectures 3.23 and 3.24 on p. 1166. The former is an equivalence involving parity and the larger member of a twin pair. The latter lists the two pairs. We use the definition directly, without relying on Corollary 3.22. Their Theorem 4.1 explains the chromatic-gap application.
2. X. Xu, Z. Xie and S. P. Radziszowski (2004), [A constructive approach for the lower bounds on the Ramsey numbers R(s,t)](https://doi.org/10.1002/jgt.20038), JGT 47, 231–239. [Author PDF](https://www.cs.rit.edu/~spr/PUBL/paper45.pdf). Construction 1 and Theorems 2–3. When the forbidden clique has order three, the shared induced graph in this construction has no edges. Theorem 3 gives the term $s-2$.
3. X. Xu, Z. Shao and S. P. Radziszowski (2011), [More constructive lower bounds on classical Ramsey numbers](https://doi.org/10.1137/10080868X), SIAM J. Discrete Math. 25, 394–400. [Text](https://www.cs.umd.edu/~gasarch/TOPICS/CRT/xsr.pdf). Theorem 3 begins at clique order four.
4. R. Zhu, X. Xu and S. P. Radziszowski (2016), [A small step forwards on the Erdős–Sós problem concerning the Ramsey numbers R(3,k)](https://doi.org/10.1016/j.dam.2016.06.003), Discrete Appl. Math. 214, 216–221. [Preprint](https://arxiv.org/abs/1507.01133). Corollary 6 gives the four-vertex increase when a non-bicritical extremal graph exists. Their related unconditional bound involves a complete graph with one edge deleted.
5. S. P. Radziszowski, [Small Ramsey Numbers](https://doi.org/10.37236/21), Electronic J. Combin., DS1, [revision 18](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf), 24 April 2026, p. 12, items (e), (g), (h). The survey records the general step of three and the shared-subgraph bounds. For the two asymptotic questions see also [Erdős problem 544](https://www.erdosproblems.com/544).

6. Solved Conjectures, curated by Cinna Davis and OpenAI Codex, [Erdős–Sós on gaps between triangle Ramsey numbers](https://itsdavis.com/solved-conjectures/results/erdos-544-ramsey-gaps/) · [proof](https://itsdavis.com/solved-conjectures/results/erdos-544-ramsey-gaps/proof/) · [attribution](https://itsdavis.com/solved-conjectures/results/erdos-544-ramsey-gaps/review/) · [project history](https://github.com/1337isnot1337/solved-conjectures/issues/1486). Accessed 17 December 2026. The project credits OpenAI Codex for the four-cycle rule and unconditional argument dated 12 December 2026.

## Update, 17 December 2026

Reference 6 proves the same consecutive lower bound throughout the stated range. It uses replacement by the Wagner graph in the presence of a four-cycle and a separate construction otherwise. Our page 5 adds four vertices and keeps every adjacency and nonadjacency of the old graph. The overlapping numerical claim is the specialization at s = 2. The general two-parameter theorem and the deduction about Ramsey-perfect numbers are proved here without invoking that project. No claim of priority or exhaustive novelty search is intended.

## Earlier search record, 12 December 2026

We compared the primary statements above and searched the public web and indexed arXiv text using variants of “Ramsey twins”, “Ramsey-perfect”, “chromatic gap”, “consecutive Ramsey numbers”, “Erdős–Sós”, “triangle Ramsey numbers”, “R(3,s+t-1)”, “R(3,k+1) − R(3,k)”, “composition”, “additive lower bounds” and the authors' names. Searches also targeted public GitHub and Zenodo results.

That initial search missed the contemporaneous work described above. Known individual values can give larger gaps. Bounds on the overall growth of the sequence do not by themselves control every successive difference. Unindexed manuscripts, recent work, alternative terminology and unpublished results may be missed. This search does not establish priority or certify current open-problem status.

## Logical dependencies

The proofs rederive the finite extremal bounds, the initial values, and the two classifications. References 1–5 supply definitions, questions, and comparisons. Their numerical tables and theorems are not imported as mathematical hypotheses. Lean uses [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55), including the degree-sum identity.
