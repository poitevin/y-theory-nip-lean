# Theorem 3.9, Step 1

## Source and scope

The manuscript snapshot is `unsettled/y_theory_nip/arxiv/v1alt/main.tex`, SHA-256
`5404b0d4b69eb9c573478cc48320cdd301d35add1c0cb12f1a787275422905f0`.
The label `thm:separable-classification` is on line 1309. Step 1 is on
lines 1323–1429, and `eq:qultradecomp` is on lines 1204–1218. The directory was
used read-only. The package uses Lean `v4.29.1` and Mathlib `v4.29.1` at
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`, with the existing local
`continuous_logic` and `norm_formula` dependencies.

The public endpoint is `YTheoryNIP.StepOne.stepOne` in
`YTheoryNIP/StepOne.lean`. Its inputs are `Ω M : Type`, `U : Ultrafilter Ω`,
`[NormedAddCommGroup M]`, `[NormedSpace ℝ M]`, `[CompleteSpace M]`,
`hM : Theory.Models theoryY (banachModel M)`, and
`[TopologicalSpace.SeparableSpace M]`. The embedding is supplied as

```lean
f : ContinuousLogic.ElementaryEmbedding (banachModel M) (analyticPowerPre U)
```

The codomain uses the standard pure rational Banach-ball structure on
`NormFormula.BanachUltrapower U NormFormula.HalfGraph.Y`. Its sorts are the
closed balls indexed by nonnegative rational radii, with the Banach metric on
each sort. The domain uses the same language on the given real Banach space.
The hypotheses give the embedding after the initial invocation of
Keisler–Shelah in the manuscript. Constructing that embedding is a separate
obligation. The final graph and order endpoints inherit the existing
`SecondBallModel.{0}` restriction, so the endpoint above covers `M` and
`Ω` in `Type 0`. The logical and analytic ball comparison and the index
ultrapower are available for an arbitrary Lean universe for `Ω`.

## 1. The signed pairs and graph in the ultrapower

| Manuscript claim | Lean declaration and statement |
| --- | --- |
| The same ultrafilter defines Λ and Z. | `Index U` is `Filter.Germ (U : Filter Ω) ℕ`. `index_lt_iff` gives eventual strict order. `index_succ_rep` and `index_pred_rep` give coordinatewise successor and predecessor. `indexUltraproductIso` identifies the strict-order structure with Mathlib's first-order ultraproduct, and `index_models_nat` proves its theory. |
| The analytic and logical powers agree. | `representative_dist_eq` identifies the Banach pseudometric of representative families. `range_ballToBanach` proves the completed image is the entire closed analytic ball, including radius zero and the boundary. `ballPowerIso` is an isometric isomorphism on every rational sort and preserves inclusion, zero, negation, addition, and rational scalar multiplication. |
| `h` and `q` are the ultralimits and restrict to M. | `tendsto_analytic_h_q` gives both real ultralimits on representative families in each positive rational ball. `quantities_along_elementary` preserves both intrinsic values on the corresponding sort of any elementary embedding. `ultraToHilbert` extends the coordinatewise renorming map by continuity, `ultraToHilbert_bijective` identifies the whole underlying space, `norm_ultraToHilbert_comparisons` gives both norm bounds, and `analytic_h_q` gives the Hilbert norm and the coordinate supremum on the entire completed analytic ball. |
| Eα and Fβ are well-defined and jointly orthonormal. | `ultraRow` and `ultraColumn` are the two cases of the quotient lift `ultraCoordinate`. `ultraCoordinate_rep` computes the value on a representative, `tendsto_inner_ofBounded` proves the real inner-product ultralimit, and `ultraCoordinates_orthonormal` handles both families jointly by indexing with `Bool × Index U`. |
| Specialization of `eq:qultradecomp` to Y. | `ultraQRep_eq_coordinate_sup` identifies the ultralimit of the concrete seminorm with the supremum of absolute coordinates over `Cell (Index U)`. The reverse inequality chooses one admissible pair at each coordinate above a common strict lower bound. `analytic_h_q` gives the completed specialization. |
| Equation (13) cuts out the actual signed pairs. | `ultraPair_norm`, `ultraEdges_separated`, and `ultraEdges_closed` give Hilbert norm one, separation by one, and closedness. `infDist_ultraEdges_sq` proves the squared-distance formula on the whole analytic Hilbert ultrapower. `analytic_edgeValue_eq_infDist` and `analytic_intrinsic_edge_image` identify the distance and the image of the actual zero set on the analytic B₂ sort. |
| The intrinsic sign quotient is the reflexive cell graph. | `powerGraphIso` sends a cell to the sign class of its positive representative in the completed logical power. It uses `ball_hilbertInner_eq` and `ultraPair_reflexive_incidence`. `analyticGraphIso` identifies the intrinsic quotient of the actual analytic power with this cell graph. The relation symbol is `CellGraph.Relation.parallel`. Its value includes equality of cells. |

The order language uses the same binary-relation signature, with the relation
reinterpreted as strict order. This is the existing
`OrderRelativization.orderLanguage`. The Banach norm on the ball sorts and the
norm in the Hilbert ultrapower are compared explicitly by the norm bounds
above.

## 2. The recovered index set

- `embeddedCells` applies Theorem 3.4 to the given embedding transported by
  `ballPowerIso`. The resulting elementary graph map lands in the actual
  cell graph of `Index U`.
- `indexSet` is `recoveredIndices (embeddedCells U f hM)`.
  `firstRow_mem_image_iff_row_image` relates the condition that the cell
  `firstRowCell hj` is in the graph image to membership in the image of the
  first row under `OrderRelativization.mapRow`. The least point is `⊥`.
- `bot_mem_recoveredIndices`, `firstSuccessor_mem_recoveredIndices`,
  `succ_mem_recoveredIndices`, and `pred_mem_recoveredIndices` verify the
  first two points and both closures. The predecessor proof includes the
  case where the predecessor is the least point.
- `recoveredSuccIso` is an order isomorphism from the subtype J onto
  `{j // j ∈ J ∧ ⊥ < j}`, with forward map given by successor.
  `embeddedFirstRowOrderIso` expresses the resulting isomorphism with the
  first-row structure of M. `stepOne` includes satisfaction of
  `CellGraph.language.completeTheory ℕ` with the strict-order structure
  on J.
- `rowAverage_error` proves the exact Hilbert error
  `‖rowAverage E F n - E ⊥‖ = 1 / Real.sqrt (n : ℝ)` for n > 0.
  `firstRowVector_mem` uses the limit in the closed linear image.
  `columnVector_mem` subtracts the recovered first-row vector.
  `recoveredIndices_countable` uses pairwise disjoint open balls around the
  orthonormal columns in the separable image. The final theorem derives
  closedness and separability of that image from the real Banach model and
  the embedding.

## 3. Cell membership and the remaining row vectors

`cell_mem_image_iff` proves both directions for an elementary map into the
cell graph. In the forward direction
`recovered_parameters_mem_image` obtains both `p_j` and `p_{s(i)}` in
the model image and uses uniqueness in the ambient graph. In the reverse
direction `CellGraph.recoveryWitness` is the manuscript's existential matrix.
It says that the witness is outside the first row, is parallel to `p_j`,
and realizes `leastAccessibleAt` for `p_{s(i)}`. This last formula includes
both membership in `A(e)` and the universal least-element clause.
`exists_mapped_witness` reflects the existential and then preserves the
entire matrix for the same witness in the ambient graph. No distinctness
hypothesis is imposed on the two parameter values.

`signedEdge_image` computes the image of the actual source intrinsic edge
set by `hilbertEmbedding U f` as `signedPairsOver (ultraRow U)
(ultraColumn U) (indexSet U f hM)`. This set contains either sign of each
pair with both indices in J. `rowVector_mem` uses the recovered pair
`⟨i, Order.succ i, Order.lt_succ i⟩` and subtracts its column vector.

The reusable recovery results in `StepOneCells.lean` start from an
elementary map into an already identified cell graph. The vector lemmas in
`StepOneRecovery.lean` additionally work with a closed linear subspace and
the membership of the indicated signed pairs, with separability used only
for countability. The final theorem derives these inputs from the specified
elementary embedding, `ballPowerIso`, the actual intrinsic edge
identification, and `powerGraphIso`. The final hypotheses are exactly those listed above.

## Build and axiom audit

Executed from this package with the pinned Lean binaries in
the Elan toolchain directory for Lean 4.29.1.
Lean reported `4.29.1`, commit
`f72c35b3f637c8c6571d353742168ab66cc22c00`.

| Command | Exit | Result |
| --- | ---: | --- |
| `lake build` | 0 | `Build completed successfully (8323 jobs).` |
| `lake env lean scripts/StepOneAxiomAudit.lean` | 0 | 137 axiom checks and 23 exact Lean signatures covering the three checkpoints and the final theorem. |
| `lake env lean scripts/GraphIndicesAxiomAudit.lean` | 0 | 32 checks. Ten depend on `[propext]`, twenty on `[propext, Classical.choice, Quot.sound]`, and two have empty axiom sets. |
| `lake env lean scripts/SignedQuotientAxiomAudit.lean` | 0 | 22 checks, all with `[propext, Classical.choice, Quot.sound]`. |
| `lake env lean scripts/InterpretationAxiomAudit.lean` | 0 | 94 checks, all with `[propext, Classical.choice, Quot.sound]`. |

The Step 1 audit reported the following sets.

| Axioms | Declarations |
| --- | --- |
| `[propext]` | `CellGraph.recoveryWitness` |
| `[propext, Quot.sound]` | `Index`, `indexStructure`, `recoveredIndices`, `bot_mem_recoveredIndices`, `firstRow_mem_image_iff`, `recoveredOrderStructure` |
| `[propext, Classical.choice, Quot.sound]` | The other 130 audited declarations, including `stepOne` |

The Lean source scan for `sorry`, `admit`, `axiom`, and `sorryAx` in the
package source and scripts returned zero matches. The final endpoint depends
only on the three standard Lean axioms shown above.

Step 1 is complete at `Type 0` with the embedding supplied. Extending the
end-to-end statement to larger universes requires generalizing the existing
intrinsic quotient interpretation. The existence of the elementary embedding
and the orthogonal decomposition in Step 2 are separate obligations.

The later [Theorem 3.9 verification](THEOREM_3_9_VERIFICATION.md) supplies the
embedding and applies Steps 1 and 2 to obtain the unconditional classification.
