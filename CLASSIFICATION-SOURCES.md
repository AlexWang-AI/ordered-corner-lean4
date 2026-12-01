# Classification of single ordered 2 × 2 patterns and its literature sources

With the row and column orders fixed, a copy must match all four entries.
Polynomial removal means that there exist positive constants $c,C$ such that
a binary matrix requiring at least $ε n^2$ edits to eliminate the pattern
contains at least $c ε^C n^4$ ordered copies, for $0 < ε ≤ 1$.
The constants can depend on the pattern.

| Patterns | Number | Mathematical source |
| --- | ---: | --- |
| Exactly one zero or exactly one one | 8 | Ordered corner theorem, row reversal, column reversal, and bit complementation. |
| Constant, or two identical rows or columns | 6 | The formalization proves the explicit bound $(d/4)^8 ≤ ρ$ by two applications of a one-dimensional inversion cover and by transposition. See `CornerRemoval.Orbit.row_pattern_removal` in [StripeRemoval.lean](CornerRemoval/StripeRemoval.lean). The same qualitative conclusion follows from [Alon and Ben-Eliezer, Theorem 1.5](https://web.math.princeton.edu/~nalon/PDFS/testmatrixf4.pdf). |
| Identity and anti-identity | 2 | The formalization gives an independent proof of $(d/14)^{16} ≤ ρ$ for the identity by sorting and sampling contiguous row blocks. Bit complementation transfers the bound to the anti-identity. See [IdentityMain.lean](CornerRemoval/IdentityMain.lean). Lupini previously proved the unrestricted polynomial-removal result. [Lupini, Theorem 5.5, p. 8](https://doi.org/10.5281/zenodo.23618367) |

## Identity theorem and reproducibility

Lupini's Theorem 5.5 applies to square binary hosts with unrestricted edits
in both directions. It gives $C=3p$, where $p$ comes from Corollary 5.2
for a row-permutation-closed pair of $2 × 3$ patterns. The proof uses
a compatible block repair (Theorem 2.1), a triangular marker construction
(Lemma 5.4), and the Alon–Ben-Eliezer theorem (quoted as Theorem 5.1).
The bounded-rank results later in the manuscript impose extra assumptions.
[Versioned preprint](https://zenodo.org/records/23618367)

On 21 November 2026 the versioned archive listed the following artifacts.
The theorem's source label is `cor:removal`.
[Archive file manifest](https://zenodo.org/api/records/23618367/files)

| File | Bytes | Archive MD5 |
| --- | ---: | --- |
| `ordered-identity-matrix-removal.tex` | 86,574 | `800f548fc66a7a90c3d38fff57bb53e1` |
| `ordered-identity-matrix-removal.pdf` | 516,764 | `ab385a8d0ba5936b1f575550c10c15ea` |

The archive's linked GitHub repository and the corresponding public API
returned HTTP 404 on that date. A search by the repository name returned
zero public repositories. A search of the local Mathlib combinatorics
sources found no declaration for Lupini's identity result. These checks
identified no Lean proof of Lupini's argument that could be imported.
The local proof of the identity estimate uses its own block argument and
has no dependency on the external theorem. A separate Lean declaration
checks the implication from the exact real-exponent statement of
Lupini's Theorem 5.5 to the sixteen-pattern classification.
[External-statement translation](CornerRemoval/Literature.lean)
[Linked repository](https://github.com/eulogica/ordered-identity-matrix-removal)
