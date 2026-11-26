# Theorem 3.9, Step 2

## Source and hypotheses

Step 2, **Orthogonal decomposition**, is on lines 1430–1460 of
`unsettled/y_theory_nip/arxiv/v1alt/main.tex`, under
`thm:separable-classification`. The SHA-256 of `main.tex` is
`5404b0d4b69eb9c573478cc48320cdd301d35add1c0cb12f1a787275422905f0`.
The verification uses Lean and Mathlib `v4.29.1`, with Mathlib at
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. The existing local
continuous-logic and norm-geometry dependencies supply the rational-ball
language, ultrapowers, and renorming.

The final statement, `YTheoryNIP.StepTwo.stepTwo`, uses the Step 1
hypotheses. Its inputs are `Ω M : Type` (universe zero),
`U : Ultrafilter Ω`, the real normed-space instances on `M),
`[CompleteSpace M]`, `[TopologicalSpace.SeparableSpace M]`,
`hM : Theory.Models theoryY (banachModel M)`, and

```lean
f : ContinuousLogic.ElementaryEmbedding (banachModel M) (StepOne.analyticPowerPre U)
```

The embedding is in the pure rational Banach-ball language, with the
original Banach metric on each closed ball. Its existence remains the
separate embedding obligation. The order in the conclusion is the same
`StepOne.indexSet U f hM`, in the single-binary-relation language interpreted
as strict order. It is countable and satisfies the complete theory of
`(ℕ, <)`. The theorem gives the isometry, separability of the Hilbert
summand, and the intrinsic kernel and norm identities described below.

The following SHA-256 values matched before and after verification.

| File | SHA-256 |
| --- | --- |
| `bibliography.bib` | `d591714de52f67525e54704079176a3c0bbe8c709106af01f8682c863c659b92` |
| `main.aux` | `0ca7045faafdc31b52ec59c344d0550497525d658963e846266115770ae36aad` |
| `main.bbl` | `2d631af00b5ac29a5759891ce6289b01f2c32f74ddf51cfc3f38e403e7859f37` |
| `main.blg` | `95c696276a0ade1b9b98cbd76a94ec890807686ce89e6a237323bb065a30ae69` |
| `main.log` | `86610947d0bf761ab96492189a006857c412a3e95364673da987fa54b577a6bf` |
| `main.out` | `e122ab7ddf19a5633d457e730fcf9f1f25c23658a2a7dd848113953952fded03` |
| `main.pdf` | `6322dee37b963c82b1ceaea60fcafd79fb387cb10f3534b1802d12d127d5f0e7` |
| `main.synctex.gz` | `1690a716d84a7a926dc4c1ad459304175cd5399cf5ba8a865d540080836d99c3` |
| `main.tex` | `5404b0d4b69eb9c573478cc48320cdd301d35add1c0cb12f1a787275422905f0` |
| `strong_separability.tex` | `92028bd46e1c4d681fcdd27eece6a6afa3a0f7d1a8023b5eb3489dd246100924` |

## 1. Recovering the intrinsic seminorm

| Manuscript assertion | Lean endpoint |
| --- | --- |
| Distance to the actual signed zero set on the second ball | `source_infDist_edges` applies Lemma 3.2 (`edge_infDist_of_models`) and transports its metric via `hDist_recovered`. The target is the range of `edgeVector hM` in `HilbertCarrier M hM`, and every member comes from the actual source `Edge` subtype. |
| Squared distance to the signed unit vectors | `infDist_signed_units_sq` computes the infimum using both signs. `edgeVector_norm` and `edgeVector_neg` establish the unit and sign hypotheses for the intrinsic set. |
| The formula for the intrinsic seminorm | `recover_q_eq_innerSup_ball` compares the squared distance with (13) on `RationalNormBall M 2`. `recover_q_eq_innerSup` extends it to every source vector using positive scalar homogeneity. |
| The same formula in the ultrapower | `norm_hilbertEmbedding` and `sourceHilbertEmbedding` identify the recovered Hilbert norm and inner product with those of the analytic Hilbert image. `recover_q_eq_coordinate_sup` uses `StepOne.signedEdge_image` to express the result as the supremum of the absolute coordinate sums over `Pairs U f hM`. |

## 2. The two Hilbert summands

`coordinateSpan` is the topological closure of the real span of the
jointly orthonormal `coordinates` indexed by `Rows ⊕ Columns`. These are
the subtype for J and the subtype for its columns strictly above the least
point. `coordinateSpan_le_image` uses `StepOne.stepOne` and closedness of
the Hilbert image, proved in `isClosed_sourceImage`. The submodule
`complement` is the intersection of the ambient orthogonal complement of
`coordinateSpan` with `StepOne.sourceImage U f`. Its norm and inner
product are inherited from the ambient Hilbert ultrapower. Its completeness
follows from `complement_closed`, and `exists_split` uses orthogonal
projection to decompose every point of the image.

`signedEdge_mem_coordinateSpan` proves that the source signed zero set maps
into the closed span. `q_add_complement` proves invariance under adding a
complementary vector, for any starting vector in the image. `norm_split_sq`
then gives the manuscript's norm-square formula on the two summands, using
the transferred norm decomposition of Lemma 3.1.

## 3. The isometry and kernel

`CoordinateSpace` is the actual `WithLp 2` product of the two real
`lp … 2` spaces. The second `lp` index type omits the least column.
`coordinateIso` is the real-linear Hilbert isometry onto
`coordinateSpan`. It uses Hilbert bases indexed by the disjoint union of the
rows and columns. `inner_coordinateIso` verifies their coefficient
identification.

`qJ` takes the supremum of absolute row-plus-column coefficients over
admissible pairs, as stated by `qJ_apply`. `qJ_eq_intrinsic` identifies that
seminorm under `coordinateIso` with the source intrinsic seminorm on the
span. `CoordinateBanach` applies the augmented norm using
`NormFormula.AugmentedSpace`. `forwardIsometry` is the surjective real-linear
isometry from the `WithLp 2` product of `CoordinateBanach` and
`complement` onto the original Banach carrier M. `forwardIsometry_apply`
computes its Hilbert image as the sum of the coordinate and complementary
vectors. `complement_separable` obtains separability from the separable
source Hilbert image.

`exists_common_column` uses the successor of the maximum of two rows.
`qJ_eq_zero_iff` uses that column to make the row coefficients constant,
then uses square summability along the initial successor chain to make the
constant zero. The least row forces each remaining column coefficient to
vanish. `mem_complement_iff` and `complement_eq_kernel_image` identify
the complement with the image of the intrinsic kernel. `norm_eq_h_on_complement`
and `norm_fromComplement` give the original Banach norm and the inherited
Hilbert norm on those vectors.

## Build and audit

Both commands used the pinned Lean `v4.29.1` binaries from the existing
toolchain.

| Command | Exit | Result |
| --- | ---: | --- |
| `lake build` | 0 | `Build completed successfully (8328 jobs).` |
| `lake env lean scripts/StepTwoAxiomAudit.lean` | 0 | 60 public declarations audited and 21 exact Lean signatures printed. Every audited declaration, including `stepTwo` and `forwardIsometry`, depends on `[propext, Classical.choice, Quot.sound]`. |

The build and audit produced no warnings. The Lean source scan for
`sorry`, `admit`, `axiom`, and `sorryAx` returned zero matches.

Step 2 gives the forward classification at `Type 0` with the elementary
embedding supplied. The existence of that embedding remains a separate
obligation.
