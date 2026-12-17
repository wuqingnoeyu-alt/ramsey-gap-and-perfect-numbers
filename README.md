# Triangle Ramsey numbers and the chromatic gap

**[Read the paper (PDF)](paper/ramsey.pdf)** · [LaTeX](paper/ramsey.tex) · [Lean statements](lean/Statements.lean) · [Reproduce](REPRODUCE.md) · [Audit](verification/AUDIT.md)

[Zifan Yang](https://orcid.org/0009-0001-5215-9481) · Research preprint · Revised 17 December 2026

**Version 1.1 · [Correction and counterexample](ERRATUM.md)** — Please replace the earlier four-cycle diagram and the order of its vertices on page 5 and in both short notes. The composition theorem and its Lean proof are unchanged.

[Zenodo v1.1 · DOI 10.5281/zenodo.25314089](https://doi.org/10.5281/zenodo.25314089) · [All Zenodo versions](https://doi.org/10.5281/zenodo.25311490) · [Download the corrected supplement](paper/Ramsey-Supplement.zip)

This archive builds on [the repository snapshot](https://github.com/wuqingnoeyu-alt/ramsey-gap-and-perfect-numbers/tree/22a37ede945cfa1360321d699e4ce4d88ecdd113). The article and source in paper/ramsey.pdf and paper/ramsey.tex are the revised versions. The two short notes are signed by Zifan Yang. The Lean sources are unchanged. A fresh replay reproduced the archived log byte for byte.

A [contemporaneous proof](https://itsdavis.com/solved-conjectures/results/erdos-544-ramsey-gaps/) also gives the consecutive gap of four. Page 5 compares the two constructions and gives an induced extension with a diagram. This separate proposition is outside the Lean formalization. The finite checks in verification/extension.py cover 140,950 labeled graphs under the restrictions in REPRODUCE.md.

For integers $2 \le s \le t$ with $t \ge 4$, the paper proves

$$
R(3,s+t-1) \ge R(3,s)+R(3,t)+s-1.
$$

This improves the additive term in the triangle case of [Xu, Xie and Radziszowski, Theorem 3](https://doi.org/10.1002/jgt.20038) by one in this range. The construction duplicates adjacent vertices while keeping their sets of neighbors in the other graph disjoint. Section 3 shows why the extra cross-edges for the remaining duplicates matter.

## A self-contained proof of the four-vertex bound

For $s\ge 4$, the two-page note proves $R(3,s+1)\ge R(3,s)+4$ directly. It includes a diagram and needs no results from the longer paper.

* English · [PDF](paper/Ramsey-EN.pdf) · [HTML source](paper/Ramsey-EN.html)
* 中文 · [PDF](paper/Ramsey-ZH.pdf) · [HTML 源文件](paper/Ramsey-ZH.html)

The new vertices form a four-cycle. Its two opposite pairs are the only ways to choose two independent new vertices. Step 3 explains why either choice leaves room for at most $s-2$ old vertices. The article gives a direct argument on page 5.

## Consequences

* Setting $s=2$ gives $R(3,t+1)-R(3,t)\ge 4$ for every $t\ge4$.
* The only Ramsey twins are $\{3,6\}$ and $\{6,9\}$.
* An integer $n$ is Ramsey-perfect exactly when $n=10$. Equivalently, $n$ is even and $n-1$ is the larger member of a twin pair.

The last two conclusions answer Conjectures 3.24 and 3.23, respectively, in [Gyárfás, Sebő and Trotignon (2012)](https://doi.org/10.1016/j.jctb.2012.06.001). The bound gives no conclusion about divergence or sublinearity of the consecutive differences.

## Verification

The proof starts with finite simple graphs. It derives the small values used in the paper and requires no Ramsey table. See [the theorem map](verification/AUDIT.md), the [Lean replay](verification/lean.log) and the [finite examples](verification/examples.log). With the pinned Mathlib checkout prepared as in [REPRODUCE.md](REPRODUCE.md), run

```sh
bash verification/verify.sh /path/to/mathlib4
python3 verification/examples.py
```

AI systems contributed to the mathematical arguments, Lean formalization, verification, literature review and writing. This is a preprint without independent human peer review. The [literature review](REFERENCES.md) documents comparisons and search limits. No priority claim is made.
