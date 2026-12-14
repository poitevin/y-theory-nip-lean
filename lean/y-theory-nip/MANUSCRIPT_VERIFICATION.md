# Manuscript verification checklist

The November 22, 2026 correspondence audit covers the maintained TeX
sources at manuscript commit `8911dbd20148869553613ef25a335e5c6e4b5f3c`.
The posted [arXiv v1 source](https://arxiv.org/abs/2611.33260v1) has two
subsequent prose changes in `main.tex`, in the introduction's discussion
of Lupini and in the declaration on the use of AI.
The statements and proofs, and the file `strong_separability.tex`, agree
with the audited sources. Line references in this checklist and in the
milestone notes refer to the historical snapshots identified there.

| Audited source | SHA-256 |
| --- | --- |
| `main.tex` | `2846a02a76f04199c86bb6ac3d7d8ae4397daaa5782d8f7743d7becdb0e2c1f1` |
| `strong_separability.tex` | `c6651948cdb59de259adea5bbbfb335e4f2ce3b990afadeb6099d2b429a351df` |

The posted `main.tex` has SHA-256
`32a310c958d50dde857365bb98609ede31fe537d8edddcd91efd52c440685ed0`.
The posted `strong_separability.tex` has the audited SHA-256 above.

The tables cover all 31 labeled theorem, lemma, proposition, and corollary
environments in the two source files. Declaration names are relative to
`YTheoryNIP`. **Equivalent** means the paper's conclusion is obtained
directly or by the specified representation or companion declaration.
**Stronger** records a substantive relaxation of the hypotheses or a
broader parameter range. These verdicts concern the mathematical
correspondence in the stated presentations. Direct restrictions in the
public Lean signatures are listed below. Proof-route changes alone do
not change the verdict.
Banach-language statements use the actual closed rational ball sorts.
The [combined audit](scripts/ManuscriptAxiomAudit.lean) prints the exact
signatures and axiom reports for the library declarations, including the
[full-space proof of Lemma 3.18](YTheoryNIP/WeakPairLimitFullSpace.lean).
A [short check](scripts/WeakPairLimitFullSpaceAudit.lean) recovers the
bounds and monotonicity of the extrema using only `import YTheoryNIP`.
Linked records give the detailed proof correspondences.

## Main manuscript

| Label | Public Lean endpoints | Alignment verdict | Evidence and scope | Record |
| --- | --- | --- | --- | --- |
| `lem:interp` (line 213) | `AuxiliaryLanguage.modelBanachStructure`, `AuxiliaryLanguage.ballDistance_uniform`, `AuxiliaryLanguage.modelFormula_approximation`, `AuxiliaryLanguage.interpretedUltraproductIso`, `AuxiliaryLanguage.modelInterpretedElementary`, `AuxiliaryLanguage.modelInterpretedElementary_apply_val`, `AuxiliaryLanguage.interpretedUltraproductIso_apply_rep` | **Equivalent** | For each rational radius the carrier is the norm-excess zero set. Distance is normalized by the positive sort bound. The augmented metric and operations are checked on that carrier. `modelInterpretedElementary` uses the restricted auxiliary map between independent carrier universes. Its pointwise theorem checks the map on each original ball. `interpretedUltraproductIso_apply_rep` checks the canonical comparison on representatives. | [Details](AUXILIARY_INTERPRETATION_VERIFICATION.md) |
| `lem:ord` (line 299) | `DiscreteOrderTheory.realizes_of_truncated_gaps`, `DiscreteOrderTheory.sameType_iff_truncated_gaps`, `DiscreteOrderTheory.least_sameType`, `DiscreteOrderTheory.discrete_orders_elementarily_equivalent` | **Stronger** | The two discrete orders may live in different Lean universes. `gapMatch_iff_intervals` uses extended interval cardinalities, and the audited rank bound is exactly 2^d − 1. The complete-type equivalence and all sentence comparisons are present. The tuple clauses also allow the empty tuple. | [Details](#exact-discrete-order-lemma) |
| `lem:orbit` (line 375) | `AuxiliaryLanguage.orbitLemma_auxiliary`, `AuxiliaryLanguage.orbitLemma_banach` | **Stronger** | The abstract endpoints use a separated model with complete Hilbert sorts in any carrier universe. `SupportMatch` requires a bijection on the actual supports, pure-order elementarity on finite selections, both coordinate equalities and the full Gram matrix. The two conclusions keep the specified common auxiliary and interpreted Banach radii. The ambient model need only satisfy the auxiliary theory. | [Details](AUXILIARY_INTERPRETATION_VERIFICATION.md) |
| `lem:gap-restriction` (line 481) | `TruncatedGaps.Match.restrict` | **Equivalent** | `Match.restrict` takes the restriction as an order isomorphism with its pointwise commuting identity. For the paper's T the codomain is the finite image f(T), and restricting f supplies those inputs. The output compares the initial and successive gaps, including the empty subset. | [Details](FORMULA_APPROXIMATION_VERIFICATION.md) |
| `lem:formula-approximation` (line 520) | `FormulaApproximation.uniform_formula_approximation` | **Equivalent** | The existential δ and positive L precede both finite supports and both tuples. The concrete closed rational sorts fix the radius bound. `Data` includes the outside coefficients, both matched coordinate families, and the full Gram matrix. The conclusion has the strict ε error. | [Details](FORMULA_APPROXIMATION_VERIFICATION.md) |
| `lem:relative-positions` (line 619) | `RelativePositions.class_eq_iff`, `RelativePositions.partition_polynomial`, `RelativePositions.SameData.matching` | **Stronger** | Class equality is precisely intersection with B, complementary-interval counts, and the truncated gap profile including union cardinality. The bound counts the quotient with a constant chosen before B and exponent k. `SameData.matching` checks the map fixing B and its restrictions over all S ⊆ B. Zero cutoffs and zero size bounds are also accepted. | [Details](#exact-relative-positions-and-hilbert-net) |
| `lem:hilbert-net` (line 674) | `HilbertEvaluationCover.exists_evaluation_net` | **Stronger** | The center finset is a subset of the attained closed-ball evaluation image. Distances use the finite product supremum metric. The stated exponent 2 * correctionCount R ρ depends only on R and ρ. The carrier can be any real inner-product space, with completeness unnecessary. | [Details](#exact-relative-positions-and-hilbert-net) |
| `prop:determined-subsets` (line 741) | `DeterminedSubsets.determined_subsets_polynomial` | **Equivalent** | The constants are chosen before n and the rows. The finset counts precisely subsets of Fin n with a single parameter tuple realizing the two weak threshold inequalities. The row and parameter sorts are fixed in the formula context. | [Details](FULL_NIP_VERIFICATION.md) |
| `thm:main` (line 839) | `FullNIP.uniform_finite_ip_bound`, `FullNIP.theoryY_nip` | **Equivalent** | All finite row/parameter contexts in the pure rational Banach-ball language are covered. `uniform_finite_ip_bound` chooses a bound before the model and rows for each threshold gap, in every carrier universe. | [Details](FULL_NIP_VERIFICATION.md) |
| `lem:intrinsic-h` (line 879) | `IntrinsicGeometry.inf_secondDifference`, `IntrinsicFormula.eval_hilbertSquareFormula_Y`, `IntrinsicFormula.norm_comparisons_of_models`, `IntrinsicFormula.recover_eq_ball` | **Stronger** | The concrete infimum is over the Banach radius-three ball at t = 1/(4R), with the Hilbert norm on the right. It holds for any real R > 0 and needs only the discrete successor assumptions. The recoveries of h, q and the inner product use normalized rational-ball formulas. The parallelogram and norm comparisons transfer in abstract models, with actual Hilbert geometry recovered on Banach carriers. | [Details](THEOREM_3_4_VERIFICATION.md) |
| `lem:edge-set` (line 933) | `IntrinsicFormula.edge_infDist_of_models`, `IntrinsicFormula.uniformlyDefinable_restrictedInf`, `IntrinsicFormula.uniformlyDefinable_restrictedSup`, `IntrinsicFormula.uniformlyDefinable_banachDistance`, `IntrinsicFormula.edgeValue_Y_zero_iff` | **Equivalent** | The decoded function is sqrt(max(0, h² + 1 − √2 q)) on B₂. `edgeValue_Y_zero_iff` identifies the concrete signed pairs. `edge_infDist_of_models` uses the recovered Hilbert metric, while uniform restriction of predicates uses the original Banach sort and its metric. The complete separated B₂ hypothesis is the metric-model convention. | [Details](THEOREM_3_4_VERIFICATION.md) |
| `lem:graph-indices` (line 1019) | `CellGraph.realize_thetaCorner`, `CellGraph.realize_thetaFirstRow`, `CellGraph.realize_thetaEarlier`, `CellGraph.realize_recovers_of_offFirstRow`, `CellGraph.existsUnique_cell_of_recovers` | **Equivalent** | The single binary symbol has the reflexive shared-row-or-column semantics. The audited formulas identify the first row, its order, the unique column parameter and the least accessible parameter. The uniqueness theorem and equal-parameter valuation cover the case j = s(i). | [Details](README.md#statement-and-scope) |
| `thm:order-interpretation` (line 1100) | `IntrinsicFormula.concreteOrderIso`, `IntrinsicFormula.interpretedOrder_models`, `IntrinsicFormula.orderElementaryEmbedding`, `IntrinsicFormula.translate_agrees`, `IntrinsicFormula.quotientElementaryEmbedding` | **Equivalent** | The sign quotient is on the actual radius-two zero set. The concrete order is isomorphic to the pure order of ℕ, and all interpreted orders satisfy its complete theory. Both induced elementary maps act on the original carriers of `SecondBallModel.{u}` and `SecondBallModel.{v}`, with independent universe levels. | [Details](THEOREM_3_4_VERIFICATION.md) |
| `cor:first-row-definable` (line 1155) | `IntrinsicFormula.uniformlyDefinable_signedFirstRowSup`, `IntrinsicFormula.uniformlyDefinable_signedFirstRowHilbertDistance`, `IntrinsicFormula.uniformlyDefinable_signedFirstRowBanachDistance`, `IntrinsicFormula.uniformlyDefinable_signedFirstRowInf` | **Equivalent** | The concrete set is exactly the signed first row. On `SecondBallModel.{u}` for arbitrary `u`, both restricted quantifiers range over the actual signed representatives on B₂. The Hilbert distance predicate is uniform for every rational R including zero, and decoding multiplies by R+3. A companion predicate gives the Banach distance. | [Details](SIGNED_FIRST_ROW_VERIFICATION.md) |
| `lem:ultra-relabel` (line 1198) | `OrderPowerRelabel.sumPowerIso_row`, `OrderPowerRelabel.sumPowerIso_column`, `OrderPowerRelabel.fullPowerIso_row`, `OrderPowerRelabel.fullPowerIso_column` | **Stronger** | The ultrafilter index, both orders, and the fixed Hilbert summand may live in independent universes. The specified Banach isometries send arbitrary row and column germs to their images under the supplied order isomorphism over the same ultrafilter. The full action includes the least column. The representative checks identify the axes with the classes of the pointwise Banach axes. The order hypotheses are countability, a least point, and no greatest point. | [Details](LEMMA_3_7_VERIFICATION.md#lemma-36-action-on-arbitrary-germs) |
| `lem:successor-inclusion` (line 1243) | `Lemma37.full_elementarilyEquivalent_modelsNat`, `InitialCoordinateEmbedding.concreteElementary_modelsNat` | **Equivalent** | Sentence equivalence follows from the two countable pure-order modelhood inputs, with independent order universes. The initial-coordinate embedding builds the order instances from modelhood. Its pointwise ball value is `concreteLinear`, and the two axis lemmas send each row and column to the corresponding successor-chain coordinate, including the least column. | [Details](LEMMA_3_7_BACK_AND_FORTH.md) |
| `lem:add-hilbert-summand` (line 1277) | `AddHilbertSummand.addHilbertSummand` | **Stronger** | `canonical` is literally (z,k) ↦ (z,(k,0)) in the nested Hilbert-sum representation. `addHilbertSummand` proves elementarity of its actual rational-ball restriction. The Lean proof needs a countable order with bottom and no maximum, and completeness and separability of the added summand. Only the added summand requires completeness and separability. The order and the two Hilbert carriers have independent universe levels. | [Details](STEP_3_VERIFICATION.md) |
| `thm:separable-classification` (line 1325) | `Classification.theorem3_9_original`, `Classification.isometry_iff_intrinsic`, `Classification.Presentation.baseElementaryOn_apply`, `Classification.theorem3_9`, `StepOne.stepOne`, `StepTwo.stepTwo`, `Lemma37.stepThree_modelsNat`, `StepFour.stepFour`, `Classification.Presentation.baseElementary_apply`, `Classification.Presentation.isometry_iff`, `PrimeModel.exists_presentation_of_separable` | **Equivalent** | The classification biconditional gives the surjective real-linear isometry and prescribed elementary zero-summand inclusion on the original separable carrier. The isometry criterion compares the interpreted orders and intrinsic Hilbert kernels on two original carriers in independent universes. Type 0 presents the recovered coordinates internally. | [Details](THEOREM_3_9_VERIFICATION.md) |
| `lem:index-block-form` (line 1518) | `IndexBlocks.decomposition_modelsNat` | **Stronger** | For `J : Type u` in any universe, the finite closed-interval equivalence gives the convex ordered quotient. The initial class is the successor chain, and the noninitial fibers have type ℤ. The isomorphism has the stated ordered-sum target for every linear order satisfying `ModelsNat J`, without a countability hypothesis. | [Details](INDEX_BLOCKS_VERIFICATION.md) |
| `cor:separable-spectrum` (line 1544) | `SeparableSpectrum.separable_spectrum` | **Equivalent** | The cardinal equality is exactly continuum for isometry classes of complete separable models. The quotient uses surjective real-linear isometry, as in the classification. Type 0 representatives suffice by separable-carrier shrinking. | [Details](SEPARABLE_SPECTRUM_VERIFICATION.md) |
| `cor:prime` (line 1573) | `PrimeModel.primeSpace_isPrime`, `PrimeModel.isPrime_iff` | **Equivalent** | `primeSpace_isPrime` specifies the omitted-column natural space and embeds it into every complete actual Banach model in the target universe. `isPrime_iff` proves uniqueness up to surjective real-linear isometry for arbitrary source and target universes. | [Details](PRIME_MODEL_VERIFICATION.md) |
| `thm:embedding-normal-form` (line 1621) | `EmbeddingNormalForm.theorem3_13`, `EmbeddingNormalForm.converse_bijective`, `EmbeddingNormalForm.Data.linearMap_val`, `EmbeddingNormalForm.converse_val` | **Equivalent** | The data are the elementary order embedding, a sign and a real Hilbert linear isometry into the target summand. `Data.linearMap_val` exposes the displayed formula. Uniqueness tests the actual map on every rational ball, and `converse_val` checks the particular map attached to each triple. The orders and Hilbert spaces have four independent carrier universes. | [Details](THEOREM_3_13_VERIFICATION.md) |
| `cor:algebraic-closure` (line 1746) | `PrimeClosure.cor_algebraic_closure` | **Equivalent** | The saturation and strong homogeneity hypotheses with κ ≥ ℵ₁ make the monster convention explicit. The result is sortwise for any given prime embedding, with the parameter in the appropriate ball image and nonzero as a Banach vector. Both singleton closures are the full prime image, and the two empty-set closures have the stated distinct values. | [Details](ALGEBRAIC_CLOSURE_VERIFICATION.md) |
| `cor:automorphism-group` (line 1785) | `AutomorphismGroup.cor_automorphism_group` | **Equivalent** | The multiplicative isomorphism uses the classified normal form on the original coordinate model, with independent order and Hilbert universes. Sortwise convergence on the rational balls is shown equivalent to pointwise norm convergence on vectors. The sign topology is discrete, the order topology is pointwise on the discrete order, and the Hilbert factor uses strong operator convergence. | [Details](AUTOMORPHISM_GROUP_VERIFICATION.md) |
| `cor:order-blocks` (line 1814) | `OrderBlockAutomorphisms.cor_order_blocks`, `OrderBlockAutomorphisms.cor_order_blocks_at` | **Stronger** | For `I : Type u` in any universe, `cor_order_blocks_at` takes the chosen origins and returns a topological group isomorphism. Its inverse acts by block motion and target-indexed shifts. The product-of-discrete topology on shifts and pointwise topology on the block order are checked. The origin-free companion chooses origins internally. The proof applies to arbitrary models of the order theory, with the least point supplied by the `OrderBot I` instance. | [Details](ORDER_BLOCK_AUTOMORPHISMS_VERIFICATION.md) |
| `cor:index-embeddings` (line 1853) | `IndexEmbeddingBlocks.cor_index_embeddings`, `IndexEmbeddingBlocks.cor_index_embeddings_at`, `IndexEmbeddingBlocks.map_initial_chain`, `IndexEmbeddingBlocks.at_apply_initial`, `IndexEmbeddingBlocks.at_apply_block`, `IndexEmbeddingBlocks.at_extract_block` | **Stronger** | `cor_index_embeddings_at` takes the two origin choices. `at_apply_initial` and `at_apply_block` verify the prescribed initial chain and the source-indexed translation formula. The equivalence gives both directions on the original orders in independent universes, with no countability assumption. | [Details](INDEX_EMBEDDINGS_VERIFICATION.md) |
| `cor:no-QE` (line 1891) | `QuantifierElimination.theoryY_no_qe`, `QuantifierElimination.expandedTheory_no_qe` | **Equivalent** | The pure and expanded rational-ball complete theories are treated separately. The witnesses have equal quantifier-free values, including the normalized h and q predicates in the expansion, and a formula separates them. The same obstruction rules out uniform quantifier-free approximation in each carrier universe by elementary transport to the lift of the concrete witness. | [Details](NO_QUANTIFIER_ELIMINATION_VERIFICATION.md) |
| `thm:SOP` (line 1931) | `StrictOrderProperty.theoryY_sop`, `StrictOrderProperty.sop_of_elementary` | **Equivalent** | The audited quantifier-free formula has the displayed normalized value on B₂ × B₂. `SOPWitness` checks adjacent monotonicity for every element of B₂ and the inequality for every i < j, with margin 1/500. `sop_of_elementary` transfers the prescribed sequences to any elementary extension of the concrete model. `theoryY_sop` supplies a model with these witnesses in each carrier universe. | [Details](STRICT_ORDER_PROPERTY_VERIFICATION.md) |

## Strong separability supplement

| Label | Public Lean endpoints | Alignment verdict | Evidence and scope | Record |
| --- | --- | --- | --- | --- |
| `lem:weak-pair-limit` (line 30) | `WeakPairLimit.exists_fullSpace_translated_limits`, `WeakPairLimit.weaklyNull_omitLeastColumn`, `WeakPairLimit.exists_translated_limits` | **Equivalent** | The full-space proof uses `StepThree.fullHilbertIso` to project away the least column. It checks weak convergence after projection, equality of the seminorm and coefficient extrema, and the displayed limit for every full-space translation along the same strictly increasing subsequence. `Limits` gives boundedness and monotonicity through its companion lemmas. Lower extrema are stored with the opposite sign. The empty infinite-column term contributes zero. | [Lemma 3.18](YTheoryNIP/WeakPairLimitFullSpace.lean) · [Limit data](NORM_TYPE_REPRESENTATION_VERIFICATION.md) |
| `prop:bounded-type-representation` (line 132) | `BoundedNormTypes.exists_representation` | **Equivalent** | The hypothesis uses the pointwise closure of the displayed unit-ball norm profiles. `Representation` contains y, r₀, κ, the monotone extrema and all three bounds, and gives the value at every unit-ball point using the corresponding Hilbert norm and translated coordinate profile. The statement applies on the original coordinate sum with independent universes for the order and Hilbert summand. | [Details](NORM_TYPE_REPRESENTATION_VERIFICATION.md) |
| `thm:strong-types` (line 165) | `StrongSeparability.strong_types_coordinates`, `StrongSeparability.strong_types_classified`, `StrongSeparability.strong_types_orders`, `StrongSeparability.strong_types_separation`, `StrongSeparability.concrete_strong`, `StrongSeparability.concrete_exists_separated_extension`, `StrongSeparability.strong_types_criterion` | **Equivalent** | The criterion and separation bound apply on the original coordinate carrier with independent universes for the two summands. The type metric is the uniform distance on the pointwise-closed norm types. The two scatteredness equivalences give precisely the stated countability of lower sets. An embedding of ℚ into the block order yields continuum many types with pairwise distance at least √3 − √(3/2). | [Details](STRONG_SEPARABILITY_VERIFICATION.md) |

## Alignment findings

The audit compared the hypotheses, conclusion, and named maps of all
31 labeled statements with their Lean signatures and companion
declarations. There are 28 statements in the main manuscript and
three in the supplement. All match. In their stated presentations,
21 are equivalent and 10 have broader hypotheses or parameter ranges.
The rows cite 96 distinct public library declarations, all covered by the
combined signature and axiom audit. All seven carrier-universe flags
identified in the earlier audit are resolved.

- **Ultrapower relabeling (Lemma 3.6).** The four action theorems verify
  arbitrary-germ relabeling on the specified isometries in the completed
  Banach ultrapowers. The column theorem for the full model includes the
  least germ. The representative theorems identify the vectors in both
  isometries with the classes of their pointwise Banach representatives.
- **Prescribed inclusions (Lemmas 3.7 and 3.8 and Theorem 3.9).**
  `concreteElementary_val` and the two axis identities pin down the
  initial-chain map. `AddHilbertSummand.canonical` inserts an actual
  zero in the new summand, and the ball embedding of that map is
  elementary. `Presentation.baseElementary_apply` gives the same
  pointwise check for the classification inclusion.
- **Carrier scope.** The auxiliary orbit lemma now uses a
  universe-polymorphic elementary ultrapower embedding and countable
  order back-and-forth. The separable Banach classification uses a
  checked shrinking adapter, and prime-model uniqueness is
  universe-polymorphic.

## Direct scope of the public statements

The scope flags already cleared concerned the discrete-order lemma, the
auxiliary orbit lemma, the quotient interpretation, the signed first row,
ultrapower relabeling, convex blocks, and block automorphisms. The current
audit also checked the signatures of the other public statements.
The auxiliary interpretation now induces the prescribed Banach-ball
map between complete auxiliary presentations in independent carrier
universes. The chosen-origin criterion for elementary order embeddings
also works between orders in independent universes. The bounded
norm-type representation and the strong-separability conclusions
now apply on the original coordinate carriers. The profile isometry
also transports the criterion and separation bound to any carrier
with a classified isometric presentation.

## Banach coordinate maps on the original carriers

| Manuscript result | Public Lean endpoint and scope |
| --- | --- |
| Lemma 3.7 | `Lemma37.full_elementarilyEquivalent_modelsNat` allows countable models of the pure order theory in independent universes. `InitialCoordinateEmbedding.concreteElementary_modelsNat` gives the prescribed map from the fixed concrete `Y` to `Full J` for any universe of `J`. |
| Lemma 3.8 | `AddHilbertSummand.addHilbertSummand` and `StepThree.addHilbertSummand_modelsNat` allow independent universes for `I`, `K`, and the added summand. The latter derives the order instances from `ModelsNat I`. `AddHilbertSummand.ultrapowerIsometry_diagonal` checks the same commuting square on the actual diagonal copies. |
| Theorem 3.9, Step 3 | `Lemma37.stepThree_modelsNat` proves modelhood on the original `BanachSum I K`, with independent universes for the countable order and complete separable Hilbert summand. `StepThree.baseElementary_val` checks the zero coordinate on each original closed rational ball. |
| Theorem 3.13 | `EmbeddingNormalForm.theorem3_13`, `converse`, and `converse_bijective` cover four independent carrier universes. The converse is elementary on the actual balls by `ElementaryCoordinateEmbedding.elementary` followed by the elementary Hilbert inclusion and sign change. |
| Automorphism group | `AutomorphismGroup.cor_automorphism_group` gives the topological group isomorphism for independent universes of `I` and `K`. Its inverse acts on the original balls as checked by `cor_automorphism_group_symm_apply`. |

The finite back-and-forth uses an intermediate position in the source
carrier universe, with embeddings into the two concrete ultrapowers.
Hilbert absorption compares the two basis cardinals by lifting their
cardinalities to a common universe. The resulting basis equivalence acts
on the original Hilbert spaces.

`Classification.theorem3_9_original` gives the classification and
the elementary zero-summand inclusion on the original separable carrier.
The proof uses Type 0 presentations internally. `Classification.isometry_iff_intrinsic`
compares two original carriers in independent universes by their
interpreted orders and the lifted Hilbert dimensions of their intrinsic
kernels. [Theorem 3.9 verification](THEOREM_3_9_VERIFICATION.md#original-model-carriers)

The two appendices use the continuous-logic carrier lift of the
concrete witness. `UniformQuantifierElimination.{u}` ranges over
models in a fixed arbitrary universe, and both failure theorems
quantify over that level. `StrictOrderProperty.theoryY_sop.{u}`
supplies a witness model in the specified universe. The signatures,
formulas, and rational radii are the same at every level.

## Exact discrete order lemma

The public endpoints take `I : Type u` and `J : Type v` with independent
universe levels. Each carrier has a linear order, a least point, no
greatest point, and a successor order. The explicit predecessor
hypothesis on each carrier is `∀ y, ⊥ < y → ∃ z, Order.succ z = y`.
For models of `Th(ℕ,<)`, the order instances and predecessors come from
`OrderPresentation`. The corresponding pure-order realization and
complete-type definitions in `OrderPowerTypes` accept the same carrier
universes.

| Manuscript assertion | Lean endpoint in `DiscreteOrderTheory` |
| --- | --- |
| Part (a), rank-`d` formulas agree on increasing tuples with matching `(2^d - 1)`-truncated gaps | `realizes_of_truncated_gaps` |
| Part (b), complete order types agree exactly when all positive truncations agree | `sameType_iff_truncated_gaps` |
| Part (c), the least points have the same complete type | `least_sameType` |
| Part (c), every pure strict-order sentence has the same truth value in both orders | `discrete_orders_elementarily_equivalent` |

The related constructors `modelsNat_of_discrete` and
`elementaryOfPreservesBotSucc` now work in arbitrary carrier universes.
The ordered sum `ℕ ⊕ₗ (B ×ₗ ℤ)` is a model of the natural order theory
for a block order `B` in any universe by `SpectrumOrders.sum_modelsNat`.

`DiscreteOrderTheory.quantifierRank` counts nesting of quantifiers in
Mathlib's bounded formulas for the pure strict-order language.
`gapMatch_iff_intervals` identifies the initial gap with the extended
cardinality of `Set.Iio` at the first entry and each successive gap
with that of the corresponding `Set.Ioo`. Capping extended
cardinalities handles finite and infinite intervals uniformly.

For part (a), the proof adjoins a point strictly below the least point
in each order. Capping gaps at T corresponds to comparing successor
offsets through T+1 in the enlarged order. One move reduces an offset
bound of 2N to N when N is positive. If the chosen point is within
fewer than N steps of a named endpoint, the proof matches its exact
offset. Otherwise it chooses the Nth successor of the closest lower
named point. In particular, a gap with exactly 2N-1 interior points
permits the latter move. The bound at rank d is therefore 2^d in
offsets and 2^d-1 in gaps. The offset-one comparison with the added
bottom ensures every quantifier witness in the proof belongs to the
original order.

For part (b), `gapAtLeast` builds first-order tests for finite
thresholds, covering both the initial and successive intervals.
Agreement on all complete order formulas forces agreement on those
tests. The rank bound proves the other direction. Part (c) follows
by applying part (b) to the singleton tuples of least points and
restricting those types to sentences.

## Preliminaries reused from norm_formula

The bundled subset supplies the uniform convexity instance and the
square-root-three norm comparison. Its Banach ultrapower uses the
bounded scalar ultralimit. The counting argument uses sparse order
codes, the common-threshold IP pattern and exponential domination of
polynomials. The four additional modules for the audit give the
separability of `Y`, the double-limit definitions, the instability
proof, and the geometric conclusions. The distinct
iterated limits and instability of the norm translation are verified
by `NormFormula.HalfGraph.Y.normPredicateTranslate_not_isStableOnBounded`.
The combined audit includes that declaration and
`NormFormula.HalfGraph.Y.verified_geometric_conclusions`.

## Exact relative positions and Hilbert net

`RelativePositions.SameData B L T T'` requires equality of the
intersections with the finite base `B`, equal counts in every
complementary interval, and a truncated-gap match of the two
finite unions. `intervalPoints B T r` takes the points of `T`
outside `B` with exactly `r` base points strictly below them.
Thus zero selects the initial interval and `B.card` the final ray.
Ranks beyond `B.card` give empty intervals. The third datum uses
`TruncatedGaps.Match` along the unique increasing bijection of the
finite unions. The bijection also accounts for equality of their
cardinalities, the first entry of the paper's gap data.

`class_eq_iff` identifies equality of the actual quotient classes with
`SameData`. For the matching guarantee, the proof pairs each
complementary interval increasingly using equality of its counts and
fixes the base. The interval ranks determine the order of points in
different intervals and their comparisons with base points. Uniqueness
of the increasing bijection identifies this map with the one in the
third datum. `SameData.matching` gives the global match, checks the
image of the parameter set, and applies the gap restriction lemma to
the restriction over each subset of the base.

`partition_polynomial` supplies a constant depending only on `L` and
`k`, and proves finiteness and the bound on the quotient cardinality.
The proof chooses one representative of each class and codes its
increasing enumeration using the existing protected-neighborhood code.
Equal codes imply all three original data agree. The code includes the
enumeration length, so the exponent bound is `k` and no dummy indices
are added to a parameter set. This gives the stated degree bound with a
constant that can differ from the one in the manuscript proof.

`HilbertEvaluationCover.evaluationImage u R` is the image of the
original closed ball under simultaneous evaluation against the test
vectors. `exists_evaluation_net` chooses a vector of norm at most
`R` for each attained code, then takes its evaluation as a center.
The code-fiber estimate bounds the supremum distance to that center
by `ρ`. For a family indexed by a finite type of cardinality `n₀`,
the bound is `(n₀ + 2)^(2 * correctionCount R ρ)`. The exponent
depends only on the two positive real parameters. The proof works
also for an empty test family and needs no completeness of the
inner-product space. The full NIP proof continues to use the code
bounds directly.

## Current build and axiom audit

The [build and both audit scripts](../../README.md#build-and-check)
passed with Lean and Mathlib v4.29.1 on December 14, 2026. The combined
script checked 184 declarations. All 182 signatures and axiom reports
from the original combined audit agree with the archived output, including
universe levels. The two additions are the full-space theorem of Lemma 3.18
and the projection lemma for weakly null sequences. Both use only
`propext`, `Classical.choice` and `Quot.sound`.

## Original build and axiom audit

The audit used Lean v4.29.1 and the dependency revisions in
[`lake-manifest.json`](lake-manifest.json). The Mathlib checkout was
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. The Y library and combined audit
were at `8c575ea59730739c9099b153474ddbadaf526306`, and the local
ContinuousLogic library was at `00827b431ec72a6d8f1b67cdb494f1f6107061fc`.
The local `settled/norm_formula/lean` inputs had SHA-256
`58144827d1c03172117fe23a0e41c9404109b175ffcd05803d456bcea89f9edb`.
This digest uses Python's `json.dumps(..., sort_keys=True).encode()` on a
mapping from package-relative POSIX paths to file SHA-256 digests. It
covers `NormFormula.lean`, all `NormFormula/**/*.lean` files, `lakefile.toml`,
`lake-manifest.json`, and `lean-toolchain`.

- `lake build` exited 0 with `Build completed successfully (8473 jobs).`
- `lake env lean scripts/WeakPairLimitFullSpaceAudit.lean` exited 0.
  The full-space theorem uses `[propext, Classical.choice, Quot.sound]`.
- `lake env lean scripts/ManuscriptAxiomAudit.lean` exited 0. It printed
  182 exact signatures with universe levels and audited the same 182 declarations.
  Of these, 179 use `[propext, Classical.choice, Quot.sound]`, one uses
  `[propext, Quot.sound]`, one uses `[propext]`, and one has no axiom
  dependencies. All four Lemma 3.6 action endpoints and their four
  representative checks use `[propext, Classical.choice, Quot.sound]`.
  The polymorphic predecessor, convex-block, and topological group
  endpoints use the same three axioms, as do the four polymorphic
  discrete-order conclusions and their model and embedding companions.
  The generalized quotient interpretation, signed first-row, and
  auxiliary orbit endpoints also use those three axioms. The
  mixed-universe auxiliary interpretation map, its formula-preservation
  theorem, and its pointwise theorem have the same dependencies. The
  mixed-universe index-embedding criterion and its action theorems
  also use those three axioms. The generalized bounded norm-type
  representation and strong separability endpoints use the same three axioms.
  The coordinate-map endpoints above also use those three axioms.
  So do the original-carrier classification, the elementary inclusion,
  and the mixed-universe isometry criterion. The universe-polymorphic appendix
  endpoints also use those three axioms.
  There were no custom axioms or placeholder dependencies.

### November 21 milestone audits

- The dedicated audits also exited 0. Their signature checks and axiom
  reports for the carrier-universe update are recorded below.

  | Audit script | Signatures | Axiom reports | `[propext, Classical.choice, Quot.sound]` | `[propext, Quot.sound]` |
  | --- | ---: | ---: | ---: | ---: |
  | `Lemma37BackAndForthAxiomAudit.lean` | 10 | 49 | 47 | 2 |
  | `StepThreeAxiomAudit.lean` | 30 | 94 | 92 | 2 |
  | `EmbeddingNormalFormAxiomAudit.lean` | 18 | 57 | 56 | 1 |
  | `AutomorphismGroupAxiomAudit.lean` | 11 | 36 | 33 | 3 |

- The two appendix audits exited 0. `NoQuantifierEliminationAxiomAudit.lean`
  audited 21 declarations and `StrictOrderPropertyAxiomAudit.lean`
  audited 29. Each declaration uses `[propext, Classical.choice, Quot.sound]`.
- All ten `v1alt` SHA-256 entries matched their pre-work values,
  including the bibliography contents read through the symlink.
