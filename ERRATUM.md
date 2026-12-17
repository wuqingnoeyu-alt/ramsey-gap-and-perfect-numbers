# Correction to the four-vertex construction · 17 December 2026

This corrects page 5 of [v1.0](https://doi.org/10.5281/zenodo.25311491) and Step 4 on page 2 of both short notes, including all three diagrams.

The printed cycle p₀–q₁–p₁–q₀–p₀ was wrong. Replace it by **p₀–p₁–q₀–q₁–p₀**, without diagonals. Equivalently, add all four edges between {p₀,q₀} and {p₁,q₁}, and none within either pair. Keep the old neighbors of pᵢ equal to Xᵢ and those of qᵢ equal to {xᵢ} ∪ Dᵢ.

The previous cycle made each same-index pair adjacent, invalidating the independent-set count. In the corrected cycle, the ends of every edge have disjoint sets of old neighbors since B₀ and B₁ are disjoint. The two possible independent pairs are now exactly the pairs used by the proof. Each excludes all of the corresponding Bᵢ.

## A reproducible failure of v1.0

On vertices 0 through 7 use edges 03, 05, 14, 16, 25, 26, 27, 36, 37, 47. This graph is triangle-free and has independence number 3. Choose (x₀,x₁) = (2,6) and (w₀,w₁) = (7,3). Then X₀ = {5,7}, X₁ = {1,3}, D₀ = {4}, D₁ = {0}. The set {0,2,4,p₀,p₁} is independent in the printed construction. The corrected edge p₀p₁ prevents this, and the corrected graph has independence number 4.

## Verification scope

The error concerns the separate construction as printed. Section 3 and the Lean files use adjacency between the two endpoint classes. The main theorem and corollaries are unchanged. All 46 Lean declarations were replayed on the pinned dependencies. The induced-extension proposition on page 5 remains a paper proof. The original finite tests already implemented the correct cycle and did not check the typeset labels.

Run python3 verification/cycle.py to compare the TeX and both HTML sources with the required cycle and check the negative control above. The final PDFs were also inspected. See REPRODUCE.md for the remaining tests.
