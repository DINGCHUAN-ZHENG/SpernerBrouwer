# SpernerBrouwer

Consider the standard simplex with n ≥ 1 vertices. Label each point x by an index i with xᵢ ≠ 0. Then every iterated barycentric subdivision of the simplex has an odd number of cells whose vertices carry all labels. This Lean library proves this form of Sperner's lemma in every dimension. The cells are given by an explicit formula, and it is proved that they cover the simplex and that the open cells are disjoint. The fixed point theorems apply to the standard simplex, nonempty compact convex sets in real normed spaces and closed balls of nonnegative radius in finite dimensions.

The proof first computes the signed count over ℤ. A determinant expansion expresses this count in terms of the boundary, and subdivision commutes with the boundary. The signed count is exactly 1, so reducing modulo 2 gives Sperner's lemma.

## What is proved

**Sperner's lemma.** Let v be a tuple of points v₀, …, vₙ₋₁ in a real vector space. The cells of its barycentric subdivision are indexed by the permutations σ of the vertices. Vertex j of the cell of σ is the average of the points v(σ(i)) with i ≥ j. The cells of the k-fold subdivision are indexed by sequences of k permutations (`iterCell`). A labelling assigns one of n labels to each point of the ambient space. It is a Sperner labelling if, for every i, no point in the convex hull of the other vertices has label i. For the standard simplex, each point x of the simplex must have a label i with xᵢ ≠ 0.

| Statement | Declaration |
| --- | --- |
| A Sperner labelling forces the vertices of v to be affinely independent. | `affineIndependent_of_sperner` |
| For a Sperner labelling, the number of cells of the k-fold barycentric subdivision whose vertices carry all labels is odd. Cells are counted as sequences of permutations. | `odd_card_fullyLabelled` |
| The same count with signs is equal to 1. Each cell is counted with the product of the signs of its permutations times the sign of the permutation given by the labels. | `sum_cellSign_mul_labelSign` |
| For a Sperner labelling, the number of fully labelled cells counted as distinct vertex sets is odd. This statement takes affine independence explicitly. | `odd_ncard_fullyLabelled` |
| The three counting statements for the standard simplex in ℝⁿ and labellings with x(label x) ≠ 0. | `odd_card_fullyLabelled_standardSimplex`, `sum_cellSign_mul_labelSign_standardSimplex`, `odd_ncard_fullyLabelled_standardSimplex` |

**The subdivision.**

| Statement | Declaration |
| --- | --- |
| As a chain, the k-fold subdivision is the sum of the cells with their signs. | `iterate_subdivide_single` |
| The union of the convex hulls of the cells is the convex hull of v, even for a degenerate tuple. | `iUnion_convexHull_iterCell` |
| For affinely independent v, no point is a strictly positive convex combination of the vertices of two different cells. A cell is determined by its set of vertices. | `eq_of_sum_smul_iterCell_eq`, `injective_range_iterCell` |
| For affinely independent v there are (n!)ᵏ cells. | `ncard_cells` |
| For d+1 vertices in a real seminormed space with pairwise distances at most D, the vertices of each cell of the k-fold subdivision have pairwise distances at most (d/(d+1))ᵏ D. | `dist_iterCell_le` |

**Fixed points.** The self-maps below are continuous. In the `ContinuousOn` versions the map is defined on the ambient space and only needs to be continuous on the indicated set.

| Statement | Declaration |
| --- | --- |
| A map from the standard simplex with a finite nonempty set of vertices to itself has a fixed point. The simplex is Mathlib's `Convexity.StdSimplex ℝ ι` with its topology. | `exists_fixedPoint_stdSimplex` |
| A map from a nonempty compact convex subset of a real normed space to itself has a fixed point. The dimension may be infinite. | `exists_fixedPoint_of_isCompact_convex`, `exists_fixedPoint_of_continuousOn` |
| Schauder's theorem: let C be nonempty and convex in a real normed space, K ⊆ C compact, and f continuous on C with f(C) ⊆ K. Then f has a fixed point in K. | `exists_fixedPoint_of_mapsTo_isCompact` |
| A map from a closed ball of radius r ≥ 0 in a finite-dimensional real normed space to itself has a fixed point. | `exists_fixedPoint_closedBall` |

**Consequences.**

| Statement | Declaration |
| --- | --- |
| A closed ball of radius r in a finite-dimensional real normed space has a continuous retraction onto its sphere if and only if r ≤ 0. | `not_exists_retraction_sphere`, `exists_retraction_sphere_iff` |
| For a compact convex set C with nonempty interior in a finite-dimensional real normed space, no ambient map continuous on C takes C into its frontier and fixes every frontier point. | `not_exists_retraction_frontier` |
| The lemma of Knaster, Kuratowski and Mazurkiewicz: let v₀, …, vₙ be points of a real topological vector space and F₀, …, Fₙ closed sets such that the convex hull of {vᵢ : i ∈ s} lies in the union of the Fᵢ with i ∈ s, for every set s of indices. Then the convex hull of all points contains a point of F₀ ∩ … ∩ Fₙ. | `exists_forall_mem_of_convexHull_subset_iUnion` |
| A nonempty real square matrix A with nonnegative entries has a vector x ≥ 0 with coordinate sum 1 and A x = μ x for some μ ≥ 0. If all entries are positive, then x and μ can be chosen positive. | `exists_nonneg_eigenvector`, `exists_pos_eigenvector` |

## How the proof works

A chain is a finitely supported function from n-tuples of points to ℤ. Subdivision fixes the empty tuple. For each nonempty tuple it takes the cone from the barycentre over the subdivided boundary. The cone identities ∂(x ∗ c) = c − x ∗ ∂c for chains of nonempty tuples and ∂(x ∗ c) = c for multiples of the empty tuple show that subdivision commutes with the boundary (`boundary_subdivide`).

Sperner's lemma is proved by induction on the number of vertices. To a tuple and its labels belongs a square matrix with entries 0 and 1, whose determinant is ±1 if all labels occur and 0 otherwise. The sum of its rows is a row of ones. The expansion along this row shows that the signed count on a chain c is a signed count on ∂c in which the first label is omitted. Now ∂ passes through the subdivisions and reaches the boundary of v itself. The facet opposite to v₀ contributes 1 by induction. Every other facet misses a label and contributes 0. The statement on parity is the reduction modulo 2.

For Brouwer's theorem on the simplex, take for each k a cell of the k-fold subdivision which carries all labels. By compactness the first vertices have a convergent subsequence. The mesh tends to 0, so the vertices of each label along this subsequence converge to the same point. It lies in every member of the closed cover in the Knaster–Kuratowski–Mazurkiewicz lemma. The sets where the i-th coordinate does not increase under f give the fixed point.

For Schauder's theorem, cover K by finitely many open ε-balls with centres in K. At each f(x), assign each centre the positive part of ε minus its distance to f(x). Dividing by the sum gives continuous weights in a standard simplex. Taking the weighted average of the centres maps this simplex back into C, so a fixed point of the composite on the simplex gives an ε-approximate fixed point in C. Compactness of K and continuity on C give an exact fixed point in K as ε tends to zero.

## Modules

- [Chains](SpernerBrouwer/Chains.lean): chains of ordered tuples, boundary, cones, and subdivision with arbitrary centres.
- [Cells](SpernerBrouwer/Cells.lean): the cells of iterated barycentric subdivisions, the comparison with chains, and the mesh.
- [Sperner](SpernerBrouwer/Sperner.lean): Sperner's lemma with signs and modulo 2.
- [Subdivision](SpernerBrouwer/Subdivision.lean): the cells cover the simplex, open cells are disjoint, and the count of vertex sets.
- [StandardSimplex](SpernerBrouwer/StandardSimplex.lean): the standard simplex in coordinates and the comparison with Mathlib.
- [Simplex](SpernerBrouwer/Simplex.lean): the lemma of Knaster, Kuratowski and Mazurkiewicz and Brouwer's theorem for the simplex.
- [Convex](SpernerBrouwer/Convex.lean): approximate fixed points and Schauder's theorem.
- [The main module](SpernerBrouwer.lean): the theorems for the standard simplex, convex sets and balls, retractions, and matrices.

## Example

```lean
import SpernerBrouwer

open SpernerBrouwer Metric

/-- A continuous map of the closed unit disk to itself has a fixed point. -/
example (f : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) : ∃ z, f z = z :=
  exists_fixedPoint_closedBall 0 zero_le_one f

/-- The same for a cube. -/
example (n : ℕ) (f : C(Set.Icc (0 : Fin n → ℝ) 1, Set.Icc (0 : Fin n → ℝ) 1)) : ∃ x, f x = x :=
  exists_fixedPoint_of_isCompact_convex isCompact_Icc (convex_Icc 0 1) ⟨0, by simp⟩ f

/-- Label a point of the standard simplex by the position of a largest coordinate. -/
example (n k : ℕ) (lam : (Fin (n + 1) → ℝ) → Fin (n + 1))
    (h : ∀ (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)), x i ≤ x (lam x)) :
    Odd {s ∈ cells (fun i : Fin (n + 1) ↦ (Pi.single i 1 : Fin (n + 1) → ℝ)) k |
      lam '' s = Set.univ}.ncard := by
  refine odd_ncard_fullyLabelled_standardSimplex lam (fun x hx h0 ↦ ?_) k
  -- If the largest coordinate is `0`, then the coordinates cannot add up to `1`.
  have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ (h x i).trans h0.le
  linarith [hx.2]
```

## Boundary cases

- In Sperner's lemma the number k = 0 is allowed. The only cell is the simplex itself, and its vertices carry all labels.
- In the counting formulas n counts vertices. An affinely independent tuple with n ≥ 1 spans a simplex of dimension n − 1. For n = 0 there are no labels and hence no labellings, so the statements on labellings are empty.
- A degenerate tuple admits no Sperner labelling in this formulation. By Radon's theorem, there would be two disjoint index sets whose corresponding vertex families have intersecting convex hulls. The label at a point in the intersection would have to belong to both sets. Thus the labelling hypothesis `h` supplies the argument `affineIndependent_of_sperner h` for `odd_ncard_fullyLabelled`.
- A labelling is a function on the whole vector space, but only its values on the simplex matter.
- The hypothesis that the convex set is nonempty cannot be omitted. In `exists_fixedPoint_of_mapsTo_isCompact` the set C need not be closed.
- Dimension 0 is allowed in the statements on balls and retractions. The sphere of positive radius is then empty. A ball of radius 0 equals its sphere, so the condition r > 0 is needed.
- Nonnegative matrices may have only the eigenvalue 0. An example is the matrix with rows (0, 1) and (0, 0), so μ > 0 cannot be expected without further hypotheses.

## Comparison with Mathlib

For a finite index type ι, Mathlib's `Convexity.StdSimplex ℝ ι` is a type of finitely supported weight functions. `stdSimplexHomeomorph` identifies it with the set `standardSimplex ι` of vectors in ι → ℝ with nonnegative coordinates and coordinate sum 1. This set has the same definition as Mathlib's older `stdSimplex ℝ ι`, which is deprecated at the pinned revision. When ι is nonempty, the fixed point theorem for that set is the special case C = `stdSimplex ℝ ι` of `exists_fixedPoint_of_isCompact_convex`.

## What is not proved

- The Sperner condition is imposed at all points of the simplex, and the subdivisions are iterated barycentric subdivisions. Sperner's lemma for arbitrary triangulations is not proved.
- The library does not prove that the cells meet along common faces. It proves that they cover the simplex and that the open cells are disjoint.
- Nothing is said about uniqueness or computation of fixed points, about their number or index, or about topological invariance of dimension.
- In the theorem on nonnegative matrices, μ is not identified with the spectral radius, and neither simplicity of the eigenvalue nor uniqueness of the eigenvector is proved.
- Schauder's theorem is proved for normed spaces. Tychonoff's version for locally convex spaces is not included.

## Related work

One close comparison is [lean4-fixed-point](https://github.com/vltanh/lean4-fixed-point/blob/5f650f00b1db63837a452696331a98ca886b94a8/FixedPoint/Common/Sperner.lean). Its `Sperner.count_eq_one` counts fully labelled cells of iterated barycentric subdivisions of the standard simplex in every dimension, using double counting in `ZMod 2`. That project also proves [Brouwer via KKM](https://github.com/vltanh/lean4-fixed-point/blob/5f650f00b1db63837a452696331a98ca886b94a8/FixedPoint/Brouwer/KKM.lean) and [Schauder for compact convex sets](https://github.com/vltanh/lean4-fixed-point/blob/5f650f00b1db63837a452696331a98ca886b94a8/FixedPoint/Schauder/Convex.lean). [sperner-lean](https://github.com/Solpin-manai/sperner-lean/blob/9655203178f602a8ea7ced836a4db1ef86af0caf/Mathlibb/Sperner.lean) proves parity for arbitrary finite simplicial triangulations of the standard simplex, with the labelling condition imposed only at vertices.

[openai/math](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/SphereIsometry/Sperner.lean) proves parity for iterated barycentric subdivisions using vertex carriers and facet incidences, and separately proves a [fixed point theorem for compact convex sets](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Geometry/Convex/GeneralMahler/Brouwer/Fixed.lean). TauCeti proves [parity on a staircase grid](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/Combinatorics/TopologicalCombinatorics/Sperner.lean) and [Schauder for closed convex sets with relatively compact image](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/Analysis/Convex/SchauderFixedPoint.lean). Our Schauder statement allows a nonclosed convex domain when a compact subset of it contains the image.

Here we compute the integer sum of products of permutation signs by a chain argument. For the explicit iterated subdivisions we also prove that the permutation sequences and geometric vertex sets give the same count. The author's [OrderedSubdivision](https://github.com/DINGCHUAN-ZHENG/OrderedSubdivision/blob/1631e9239e9a8cd791c607299f9d65571164e700/README.md) already treats chains of ordered tuples and the mesh bound on chain supports. The estimate here holds for each indexed cell before any cancellation.

[Lean Pool](https://github.com/LeanPool/lean-pool/blob/2a841d4689dc29eaf48e9387c22d2f1cdadf2af1/LeanPool/Brouwer/Brouwer.lean) derives Brouwer on a simplex from Scarf's lemma. [atlas-lean](https://github.com/facebookresearch/atlas-lean/blob/94b71e972b991770039b599dcc92d5d606ff12df/MathlibExt/Combinatorics/Sperner.lean) proves grid versions of Sperner's lemma in dimensions one and two, and [derives the Knaster–Kuratowski–Mazurkiewicz lemma](https://github.com/facebookresearch/atlas-lean/blob/94b71e972b991770039b599dcc92d5d606ff12df/MathlibExt/Analysis/Convex/KKM.lean) from a private Sperner lemma for iterated barycentric subdivisions in every dimension. None of these projects is a dependency.

For the classical results see Sperner, *Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes* (1928), Knaster, Kuratowski and Mazurkiewicz, [*Ein Beweis des Fixpunktsatzes für n-dimensionale Simplexe*](https://pldml.icm.edu.pl/pldml/element/bwmeta1.element.bwnjournal-article-fmv14i1p11bwm) (1929), and Brown and Cairns, [*Strengthening of Sperner's Lemma Applied to Homology Theory*](https://pmc.ncbi.nlm.nih.gov/articles/PMC285253/) (1961).

## Build and verification

Use Git, Python 3.9 or later, and elan with the pinned Lean 4.36.0 toolchain. Mathlib is locked at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [lake-manifest.json](lake-manifest.json). Run these commands at the root of a fresh checkout.

```sh
lake exe cache get
python3 scripts/audit.py
lake env python3 scripts/audit.py --negative
```

For ordinary development run `lake build`. The audit builds the project itself. Start with no project directory at `.lake/build/lib/lean`. A populated dependency cache is allowed. The Mathlib cache is optional and building from source may take substantially longer.

[The audit](scripts/audit.py) checks the Lean version and commit, compares the sources, build inputs, audit scripts, README, workflow, license, citation and Git metadata files with [reviewed hashes](scripts/reviewed.json), checks dependency revisions and Git status, and requires all three object parts for each module. The hashes detect changes relative to this revision. Review intentional edits and update the corresponding hashes before repeating the checks.

[Inspection](scripts/Inspect.lean.in) loads the package root at the private level. It compares actual module membership with the [inventory](scripts/declarations.json), rejects local axioms and unsafe or partial constants, then visits dependencies of all local constants, including generated and private ones. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The script also prints explicit types and individual axiom reports for 42 named declarations and compiles the Lean example above.

The pinned toolchain's `replayFromImports` in `$(lean --print-prefix)/src/lean/LeanChecker.lean` runs in a separate process for each project module. It uses Lean's kernel and trusts the imported environments. The underlying replay skips unsafe and partial constants, hence the separate check. The optional `--fresh` requests a larger replay including imports. It can be expensive and is outside the default checks. Neither replay authenticates the compiler or the dependency cache.

The negative tests distinguish several checks. Removing a name from the pinned list triggers a digest mismatch. Requesting a nonexistent declaration separately exercises membership in the compiled project. Disposable source mutations cover unlisted modules, incomplete proofs, extra axioms, compilation errors, native evaluation, partial definitions and failed subprocesses. The source guard includes comments. Separate compiled controls test the object checker on native evaluation, a partial definition and a nonrecursive unsafe definition without the source guard. The two declaration flags have distinct diagnostics. Additional controls delete a private object part, add a stray object and change the citation and workflow files on disposable copies. The review hash file itself must be checked against the intended Git commit.

## Author, license and citation

This library grew out of earlier Lean proofs and was adapted for independent use with Mathlib. Many proofs were rewritten and further results were added on the way. The novelty of this formalization has not yet been established.

Claude (Anthropic) carried out the extraction, the rewritten and added Lean proofs, the documentation and the local verification. Astra (OpenAI Codex) assisted with independent review and revisions, including the proof that a Sperner labelling forces affine independence. The earlier project was developed with the assistance of other AI agents; its records mention Astra and Gemini-based agents. The contribution of each tool to individual proofs has not been determined. Local verification is described above. Human mathematical review and a hosted CI run require separate confirmation.

Copyright (c) 2026 Dingchuan Zheng. [Apache License 2.0](LICENSE). Dependencies retain their respective licenses.

Please cite Dingchuan Zheng, **SpernerBrouwer**, together with the commit and Lean declaration used. See [CITATION.cff](CITATION.cff).
