# Revision 1.1 · 17 December 2026

See [the correction](../ERRATUM.md). A fresh replay matched the original Lean log. The finite tests were rerun, and a source-level diagram check and a negative control were added. The original review below missed the diagram error.

# Mathematical review and replay record

**12 December 2026.** This AI-assisted review rederived the estimates, compared the definitions with the published paper, checked the public proof sources in a fresh build and tested the construction independently in Python. No substantive gap was found in the four stated conclusions. No external referee report is implied.

## What the statements quantify over

| Mathematical claim | Lean declarations in namespace `RamseyGap` |
|---|---|
| Triangle-free graphs, independent sets, cap on all independent sets | [Merge](../lean/Merge.lean) · `NoTri`, `Stable`, `Bound` |
| Finite maximum, arbitrary finite vertex types, attainment on Fin | [Canonical](../lean/Canonical.lean) · `finite_bound`, `f`, `canonical` |
| All smaller orders and the least forcing order | [Perfect](../lean/Perfect.lean) · `attainable_iff` and [Statements](../lean/Statements.lean) · `ramsey_threshold` |
| Edge minimization and growth by three | [Extreme](../lean/Extreme.lean) · `thin`, `three_gain`, `size_lower` |
| Vertex of degree at least three and choice of the two auxiliary vertices | [Branches](../lean/Branches.lean) · `centre`, `find_fork` |
| Cross-edges, independent sets missing a special set, simultaneous insertions | [Supports](../lean/Supports.lean) · `avoid_special`, `support_port` |
| Projection, triangle exclusion and construction | [Merge](../lean/Merge.lean) · `project_bound`, `no_triangle` and [Gain](../lean/Gain.lean) · `merge_gain` |
| Theorem 1 in both parameterizations | [Canonical](../lean/Canonical.lean) · `universal_gain` and [Statements](../lean/Statements.lean) · `composition` |
| Small values, gap and twins | [Twins](../lean/Twins.lean) · `R_small`, `gap_four`, `twins_iff` and [Statements](../lean/Statements.lean) · `twin_values` |
| Inverse function and Ramsey-perfect numbers | [Statements](../lean/Statements.lean) · `height_unique` and [Perfect](../lean/Perfect.lean) · `height_iff`, `perfect_iff`, `gst_323` |

## Proof checks

1. **Extremal function.** The upper recurrence follows by deleting a closed neighborhood and handles the empty graph separately. The path replacement increases order by three and independence number by at most one. The abstract parameter in `merge_gain` has upper-bound and attainment hypotheses. Both are discharged for the actual finite maximum by `canonical`. The threshold theorem quantifies over every graph on Fin n, so the notation R has the usual interpretation for positive indices.
2. **Choice of roots.** The strict inequality $2f(b)>5b$ follows from $f(b)\ge3b-1$ exactly where used, for $b\ge3$. The private-neighbor count uses a maximum independent set. If the initial arms have a common remote neighbor, the new adjacent arms have no common neighbor by triangle-freeness. There is no assumption that the two arms lie on opposite sides.
3. **Packing the copies.** The independent vertices provided by deleting an edge lie outside both closed neighborhoods. Only the endpoint classes are adjacent among the doubled classes. Each individual cross-neighborhood is independent. The two endpoint supports are disjoint, excluding the other mixed triangle. Counting original classes plus classes selected twice is exact.
4. **The potentially tight case.** When both copies of one endpoint are selected and the opposite root is absent, adding the first root works even if some inserted vertices lie in its auxiliary set. When the opposite root is present, the extra edges prevent any such insertion. The exchange in Lemma 4 removes one vertex and adds two distinct vertices. This covers $a=b$ and the empty family of ordinary duplicates at $a=1$.
5. **Boundary and translation.** The shift is $s=a+1$, $t=b+1$. At $(2,2)$ and $(2,3)$ the proposed unrestricted extension fails. At $(3,3)$ the inequality happens to hold: the 13-vertex graph in the finite tests gives $f(4)\ge13$, and the upper recurrence gives $f(4)\le13$. This last observation is outside the formal theorem. The exact initial values through $R(3,4)$ are derived by counting degrees, including the parity obstruction. The general twin statement also covers nonconsecutive indices and index one.
6. **Definition of perfection.** The inverse is unique on positive orders. The odd summands force even order at least ten, so excluding all Ramsey values of index at least two implements the published exclusion of even Ramsey numbers here. Applying the gain at $(p-1,q)$, including $p=2$, forces equality with a Ramsey value when $q\ge3$. The case $p=q=2$ gives $5+5$. The equivalence with the even successor of a larger twin is checked separately.

## Limits and controls

* [Lean replay](lean.log) covers all 46 public theorems. Four are axiom-free. The others use subsets of `propext`, `Classical.choice` and `Quot.sound`. The source scan found no proof placeholders, user axioms or native decision shortcuts. The script compiles with warnings as errors and inspects the transitive axiom list of each theorem. This relies on Lean and the pinned Mathlib environment.
* The main inequality, the consecutive gap and both conjectures have complete Lean proofs under the definitions above. The additional direct four-vertex argument, examples without the extra edges, historical comparisons and interpretation of published prose are outside the formalization.
* [Finite tests](examples.py) build the graph from the table with input orders 2, 5, 8 and 13 as appropriate. The exact independence number is computed by branching on inclusion or exclusion of a vertex. All seven tested graphs meet their caps. Removing the extra edges produces independent sets of sizes 7 and 9 where the caps are 6 and 8. See the [output](examples.log). These tests check examples only.
