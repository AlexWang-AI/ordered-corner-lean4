# Polynomial Removal for the Ordered Binary Corner

**Author:** Ziqian Wang, Xiamen University — ORCID [0009-0008-0082-2502](https://orcid.org/0009-0008-0082-2502) — [480267967@qq.com](mailto:480267967@qq.com)

Lean 4 formalization accompanying the manuscript *Polynomial Removal for the Ordered Binary Corner* (21 November 2026). Repository: [AlexWang-AI/ordered-corner-lean4](https://github.com/AlexWang-AI/ordered-corner-lean4); in the repository the manuscript is in `paper/` and the finite construction test is in `scripts/`. Public record: [isitsolved iis:2612.00646](https://isitsolved.com/journal/2612.00646/polynomial-removal-for-the-ordered-binary-corner-exponent) · [independent Lean receipt c1f6292773eb (ACCEPTED)](https://isitsolved.com/lean/receipts/c1f6292773eb).

The paper completes polynomial removal for all sixteen single ordered binary $2\times2$ patterns with explicit bounds: $(d/9)^{10}$ for the eight patterns with one exceptional entry, $(d/4)^8$ for the six constant and stripe patterns, and $(d/14)^{16}$ for the two diagonal patterns. In particular it closes the last open $2\times2$ case, Giraudin's ordered corner $P=\left(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\right)$ (November 2026). Together with Shea's $3\times3$ obstruction this shows that $3$ is the smallest side length of a single ordered binary square pattern whose polynomial removal lemma can fail.

The corner is the ordered induced binary pattern with top row $10$ and bottom row $11$. A copy uses two strictly increasing rows and two strictly increasing columns. The indices need not be consecutive. A repair may change a zero to a one or a one to a zero. Rows and columns keep their original indices when edit distance is measured.

The code is licensed under [MIT](LICENSE). The preprint is distributed
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## December 3 revision

The draft and `CornerRemoval/OpenQuestions.lean` build on public commit
`53a36db`. The independent public receipt linked above is for the earlier
release, not for this revision. See `REVISION-VERIFICATION.txt` for the
checks and scope of the revision.

## Theorems

| Result | Lean declaration |
| --- | --- |
| For every $n\ge2$, $(d/9)^{10}\le \rho$ | [CornerRemoval.polynomial_removal](CornerRemoval/Main.lean) |
| For a set $T$ hitting all original copies, $d\le t+3t^{1/3}\le4t^{1/3}$ for $n>0$ | [CornerRemoval.transversal_estimates](CornerRemoval/Transversal.lean) |
| Some maximum cell-disjoint packing has size $\nu$ with $d^3/256\le\nu/n^2$ | [CornerRemoval.packing_density](CornerRemoval/Packing.lean) |
| The same constant $9$ and exponent $10$ apply to all eight single-exception patterns | [CornerRemoval.Orbit.corner_orbit_bound](CornerRemoval.lean) |
| The bound $(d/4)^8\le\rho$ holds for patterns with two identical rows and transfers to transposes | [CornerRemoval.Orbit.row_pattern_removal](CornerRemoval/StripeRemoval.lean) |
| The bound $(d/14)^{16}\le\rho$ holds for the identity and anti-identity | [CornerRemoval.Orbit.diagonal_orbit_bound](CornerRemoval.lean) |
| Every one of the sixteen single forbidden ordered binary $2\times2$ patterns admits a polynomial removal bound | [CornerRemoval.Orbit.polynomial_removal_all_patterns](CornerRemoval.lean) |

Here $N$ counts ordered copies in the input matrix, $D$ is the minimum Hamming distance to a free matrix, $\rho=N/n^4$, $d=D/n^2$, and $t=|T|/n^2$. The finite definitions and the attainment of the minimum are in [Basic.lean](CornerRemoval/Basic.lean). The theorem about $T$ constructs a globally free repair even though $T$ only has to meet copies present before any edits.

The main proof bounds two families of inversion covers, edits expensive rows, forms nested column classes, and selects anchors. Interpolation fills the gaps between anchors in the original column order. Its edit bound applies even when different classes interleave. [Row and column projections](CornerRemoval/Projections.lean) · [Marked pivot repair](CornerRemoval/PivotsHeavy.lean) · [Sampling](CornerRemoval/SamplingClasses.lean) · [Global interpolation](CornerRemoval/InterpolationMatrix.lean)

The manuscript combines the corner theorem with published results to deduce the classification. The Lean project also gives direct proofs of all the remaining cases. The proof for the ordered identity restores column sums inside consecutive row blocks, selects rows in those blocks, and pulls the repair back to the original row positions. Lupini previously proved polynomial removal for the ordered identity. [Supplementary proof](DIAGONAL.md) · [Literature and formal statements](CLASSIFICATION-SOURCES.md)

## Reproduce the checks

The project pins Lean 4.33.0 and mathlib commit `db584cd6d46c92f209a44c0f1c829460d327499d`. The Lake manifest locks the eight transitive packages as well. With Git and elan installed, run these commands from this directory.

~~~sh
lake exe cache get
lake build CornerRemoval
lake env lean Audit.lean
~~~

The first command obtains the dependencies and their compiled library cache. The last displays the theorem signatures and their transitive axioms. The accompanying PowerShell 7 verifier also compiles every project module in an isolated directory, checks dependency revisions, and calls Lean's kernel replayer on the project declarations. Run it after obtaining the dependency cache.

~~~powershell
pwsh -File ./verify.ps1
~~~

An existing pinned package cache can be selected with `-PackagesDir`. The recorded run uses third-party library binaries from the pinned cache. Its SHA-256 manifest covers the project sources. [Verification log](VERIFICATION.txt)
