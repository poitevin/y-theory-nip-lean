# Verification through Theorem 3.4

The audited source is `arxiv/v1alt/main.tex`, now maintained at
the manuscript location. Its audited SHA-256 is
`5404b0d4b69eb9c573478cc48320cdd301d35add1c0cb12f1a787275422905f0`.
The source locations are `lem:intrinsic-h` at line 867 and equation (12),
`lem:edge-set` at line 921 and equations (13)–(15), and
`thm:order-interpretation` at line 1087. All entries in the manuscript
directory matched their pre-verification SHA-256 digests.

The package uses Lean and Mathlib v4.29.1, with Mathlib locked at
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. The local Lake dependencies are
`settled/norm_formula/lean` for the augmented norm and the concrete (Y)
and `lean/cl_lean_library` for pure Banach-ball syntax, semantic connectives,
formula moduli, complete theories, and elementary maps.

## Checkpoint 1 — Lemma 3.1

| Manuscript statement | Public Lean endpoints |
| --- | --- |
| Hilbert contribution to the symmetric second difference and convexity lower bound | `IntrinsicGeometry.secondDifference_augmented`, `IntrinsicGeometry.le_secondDifference` |
| The probes lie in the test ball, preserve the maximizing coordinate under the perturbation, and give the exact second difference used in the proof | `IntrinsicGeometry.banachNorm_probe_le_three`, `IntrinsicGeometry.q_probe_add`, `IntrinsicGeometry.secondDifference_probe` |
| The chain coordinate tends to zero and gives the reverse inequality in (12) | `IntrinsicGeometry.tendsto_chainCoordinate_zero`, `IntrinsicGeometry.inf_secondDifference` |
| Specialization to the full space (Y) and evaluation of the actual pure-language formula | `IntrinsicGeometry.inf_secondDifference_Y`, `IntrinsicFormula.eval_hilbertSquareFormula_Y` |
| The Banach-ball predicates for (h), (q), and the inner product | `IntrinsicFormula.eval_hilbertNormFormula`, `IntrinsicFormula.eval_qFormula`, `IntrinsicFormula.eval_hilbertInnerFormula`, `IntrinsicFormula.hilbertInnerValue_Y` |
| Transfer of norm comparisons, norm decomposition, compatibility under ball inclusions, parallelogram, triangle inequalities, and rational homogeneity | `IntrinsicFormula.norm_comparisons_of_models`, `IntrinsicFormula.norm_square_decomposition_of_models`, `IntrinsicFormula.hilbertSquareValue_inclusion`, `IntrinsicFormula.parallelogram_of_models`, `IntrinsicFormula.quantity_triangle`, `IntrinsicFormula.quantity_rat_smul` |
| The recovered structure on an actual Banach model | `IntrinsicFormula.recover_eq_ball`, `IntrinsicFormula.recover_smul`, `IntrinsicFormula.recoveredSeminorm`, `IntrinsicFormula.HilbertCarrier.innerProduct`, `IntrinsicFormula.HilbertCarrier.complete`, `IntrinsicFormula.hilbertInnerValue_recovered` |

The equation (12) proof represents (Y_I^\circ\oplus_2 K) by the
zero-column slice of the two (\ell_2(I)) factors and the arbitrary real
inner-product summand. The norm on the slice is the real-valued augmented
norm; the ambient norm in the equality is the Hilbert sum norm.
The proof works for real (R>0) and uses a linear order with a least
point and a strict successor at each point. Countability of (I),
completeness of (K), and the full theory of (I) are unnecessary for
this calculation. The specialization to (Y) uses the full
natural-number-indexed renorming, via vectors with zero in an auxiliary
factor. Both calculations precede all model-theoretic arguments.

The logical language is `ContinuousLogic.Examples.rationalBanachBallSignature`.
Its sorts are closed nonnegative rational Banach balls with the normalized
metric, inclusions, zero, addition, negation, and rational scalar
multiplication. It has no additional predicate symbols. The formula
`hilbertSquareFormula R` quantifies over (B_3). For positive (R),
the perturbed terms have sort (B_{13/4}). The numerator of (12) is
divided by 32 in the truth-value interval, and the resulting value is
decoded by division by `squareScale R` to obtain (h^2).
The (h) and (q) formulas scale by (R+1); the inner-product formula
affinely encodes the difference of the two normalized squares at sort (R+S).

`theoryY` is the complete closed-condition theory of the pure rational
balls of (Y). Universal bounded-sort identities transfer via
`transfer_zero`. On a model presented as a real Banach carrier with
its standard rational ball structure, `recover_eq_ball` glues the
positive rational sorts. Rational homogeneity extends to real scalars
by density and the Lipschitz estimate. Mathlib's
`InnerProductSpace.ofNorm` supplies the compatible real inner product,
and the transferred two-sided norm comparison gives completeness.
There is no classification input to any of these statements.

## Checkpoint 2 — Lemma 3.2

| Manuscript statement | Public Lean endpoints |
| --- | --- |
| Equation (13) on (Y), closedness and the signed zero set | `ConcreteEdgeDistance.infDist_edges`, `ConcreteEdgeDistance.signed_separated`, `ConcreteEdgeDistance.edges_closed`, `IntrinsicFormula.edgeValue_Y_zero_iff` |
| Intrinsic bounded formula, unit vectors, and transferred equations (14) and (15) | `IntrinsicFormula.eval_edgeFormula`, `IntrinsicFormula.unit_of_edge_zero`, `IntrinsicFormula.edge_lipschitz_of_models`, `IntrinsicFormula.edge_approximate_of_models`, `IntrinsicFormula.exists_edge_approximate` |
| Metric equivalence and completeness for the intrinsic distance | `IntrinsicFormula.hDist_laws`, `IntrinsicFormula.hilbertBall_complete`, `IntrinsicFormula.hDist_recovered` |
| Cauchy construction and distance to the actual zero set | `EdgeDistance.exists_near_zero`, `IntrinsicFormula.edge_infDist_of_models` |
| Uniform penalty estimate, restricted quantifiers, and Banach distance predicate | `IntrinsicFormula.restrictedInf_error`, `IntrinsicFormula.uniformlyDefinable_restrictedInf`, `IntrinsicFormula.uniformlyDefinable_restrictedSup`, `IntrinsicFormula.uniformlyDefinable_banachDistance` |

`edgeFormula` is the intrinsic expression of (13) divided by 3 on
(B_2). The distance theorem installs the transferred Hilbert distance
as a separate metric on the same second ball. Its completeness follows
from completeness of the original Banach metric on that sort.
`SecondBallModel.ofBanach` supplies the latter from a complete real
Banach carrier. The Cauchy proof uses geometric errors (\varepsilon/(8\,2^n)).
The penalty theorem uses the intrinsic metric to find a nearby zero and
uses the Banach metric to apply the formula modulus. The comparison
(d_B\le\sqrt3\,d_H) gives the error at (\sqrt3/n).
Uniform approximations are taken over the models of the theory at once,
and the same estimate yields restricted quantifiers for predicates
already given by uniform formula approximations.

## Checkpoint 3 — Theorem 3.4

| Manuscript statement | Public Lean endpoints |
| --- | --- |
| Negation on the zero set and the actual sign quotient | `IntrinsicFormula.negEdge_negEdge`, `IntrinsicFormula.intrinsicSignSetoid`, `IntrinsicFormula.IntrinsicSignClass` |
| Descended (\Delta,\mu), discreteness, equality and reflexivity | `IntrinsicFormula.intrinsicDelta`, `IntrinsicFormula.intrinsicMu`, `IntrinsicFormula.intrinsicDelta_eq_zero`, `IntrinsicFormula.intrinsicDelta_eq_one_iff`, `IntrinsicFormula.intrinsicMu_discrete`, `IntrinsicFormula.intrinsicMu_self` |
| Translation of classical formulas into pure Banach predicates, with evaluation agreement | `IntrinsicFormula.translate_uniformlyDefinable`, `IntrinsicFormula.translate_agrees`, `IntrinsicFormula.translateFormula_realize` |
| Elementary maps and classical sentences on the quotient | `IntrinsicFormula.quotientElementaryEmbedding`, `IntrinsicFormula.intrinsicQuotient_sentence_iff` |
| First-row definability and relativization, concrete identification, natural-number theory, and elementary maps | `OrderRelativization.relativize_formula_realize`, `IntrinsicFormula.concreteQuotientIso`, `IntrinsicFormula.concreteOrderIso`, `IntrinsicFormula.interpretedOrder_models`, `IntrinsicFormula.orderElementaryEmbedding` |

The classical graph language is the same single-relation Mathlib language
verified in Lemma 3.3. The first-row order language uses one binary symbol
with the interpretation supplied by `thetaEarlier`, and that symbol is
interpreted as strict less-than on Lean's `ℕ`. The map on the concrete
first row uses zero-based indices, so the class of the cell ((0,n+1))
represents (n). The translation takes value one for classical truth and
uses a restricted infimum for the primitive classical universal
quantifier. Mathlib's existential quantifier is derived by negation of
a universal negation, which yields the corresponding restricted supremum.
The quotient and order endpoints use `SecondBallModel.{u}` for any
carrier universe `u`. The source and target of each elementary map
can live in independent universes. `SecondBallModel.ofBanach` supplies
the instance from the standard rational closed balls of a complete
real Banach space satisfying `theoryY`. The abstract endpoints take
a separated rational-ball structure satisfying that theory and a
proof of completeness on `B₂`.

## Universe transport and exact maps

`SecondBallModel.universeLift` uses the logic library's sortwise
`ULift` isomorphism. It preserves the theory and completeness on
`B₂`. To transfer the binary identities from concrete `Y`, the proof
lifts that model to the carrier universe of the comparison model.
The map on the signed zero set is surjective under this isomorphism.

`translate_isomorphism` verifies the value of the translation under
any structure isomorphism. For the two-universe sentence and embedding
comparisons, the proof lifts both models to their common maximum
universe and uses the existing uniform approximation there. In
`quotientElementaryEmbedding`, the map on the original models still
takes the sign class of `e` to the sign class of the image of `e`
under the given elementary map. `orderElementaryEmbedding` restricts
that map to the definable first row.

The classical syntax and rational-ball symbols are the same in every
universe. The full-carrier norm reconstruction uses the standard
presentation of a real normed vector space. The abstract interpretation
requires separation and completeness of the second ball. No
representation theorem for arbitrary prestructures is used.

## Build and audit

`lean/cl_lean_library` was read at commit
`00827b431ec72a6d8f1b67cdb494f1f6107061fc`.
Run the following from this Lake package.

```sh
lake build
lake env lean scripts/InterpretationAxiomAudit.lean
```

The universe generalization passed `lake build` with 8473 jobs. The
current [combined audit](MANUSCRIPT_VERIFICATION.md#build-and-axiom-audit)
prints the mixed-universe signatures and audits the interpretation
endpoints. The separate `InterpretationAxiomAudit.lean` run exited 0
with all 94 declarations reporting `[propext, Classical.choice, Quot.sound]`.
The ten `v1alt` SHA-256 entries matched the starting snapshot.

The original Type 0 run invoked the installed pinned Lake binary directly.
The full build exited 0.

```text
✔ [8287/8293] Built YTheoryNIP.QuotientPredicates (10s)
✔ [8288/8293] Built YTheoryNIP.RecoveredBanach (10s)
✔ [8289/8293] Built YTheoryNIP.ClassicalTranslation (5.1s)
✔ [8290/8293] Built YTheoryNIP.QuotientElementarity (4.0s)
✔ [8291/8293] Built YTheoryNIP.OrderInterpretation (5.1s)
✔ [8292/8293] Built YTheoryNIP (4.1s)
Build completed successfully (8293 jobs).
```

The checkpoint targets `YTheoryNIP.RecoveredBanach`,
`YTheoryNIP.RestrictedQuantification`, and
`YTheoryNIP.OrderInterpretation` exited 0, in that order.

```text
Build completed successfully (8281 jobs).
Build completed successfully (8280 jobs).
Build completed successfully (8289 jobs).
```

The source scan for proof placeholders and declared axioms across
`YTheoryNIP.lean`, `YTheoryNIP/`, and `scripts/` returned no matches
(`rg` exit 1).

The two earlier audits also exited 0, covering 32 graph declarations
and 22 concrete quotient declarations. The checkpoint audit exited 0
and reported exactly the three standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound` for each of 94 declarations.
The exact output follows.

```text
'YTheoryNIP.IntrinsicGeometry.secondDifference_augmented' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicGeometry.le_secondDifference' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicGeometry.q_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicGeometry.banachNorm_probe_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicGeometry.q_probe_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicGeometry.secondDifference_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicGeometry.tendsto_chainCoordinate_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicGeometry.inf_secondDifference' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicGeometry.inf_secondDifference_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.hilbertSquareFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.eval_hilbertSquareFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.eval_hilbertSquareFormula_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.theoryY' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.sentenceValue_eq_of_models' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.transfer_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.banachNormValue_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.hilbertNormValue_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.qValue_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.hilbertInnerValue_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.norm_comparisons_of_models' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.norm_square_decomposition_of_models' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YTheoryNIP.IntrinsicFormula.hilbertSquareValue_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.parallelogram_of_models' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.eval_hilbertNormFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.eval_qFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.eval_hilbertInnerFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.quantity_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.quantity_rat_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.recover_eq_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.recover_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.recover_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.recover_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.recoveredSeminorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.recover_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.HilbertCarrier.innerProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.HilbertCarrier.continuousLinearEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YTheoryNIP.IntrinsicFormula.HilbertCarrier.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.hilbertInnerValue_recovered' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.recover_h_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.recover_q_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.ConcreteEdgeDistance.infDist_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.ConcreteEdgeDistance.signed_separated' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.ConcreteEdgeDistance.edges_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.ConcreteEdgeDistance.edgeDistance_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.EdgeDistance.exists_near_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.EdgeDistance.penalizedInf_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.eval_edgeFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.edgeValue_Y_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.unit_of_edge_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.edge_lipschitz_of_models' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.edge_approximate_of_models' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.hDist_laws' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.hilbertBall_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.hDist_recovered' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.edge_infDist_of_models' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.SecondBallModel.ofBanach' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.eval_penaltyFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.restrictedInf_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.restrictedInf_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.uniformlyDefinable_restrictedInf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YTheoryNIP.IntrinsicFormula.uniformlyDefinable_restrictedSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YTheoryNIP.IntrinsicFormula.uniformlyDefinable_banachDistance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YTheoryNIP.ConcreteOrder.orderIso' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.eval_deltaFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.eval_muFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.eval_deltaFormula_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.eval_muFormula_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.uniformlyDefinable_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.uniformlyDefinable_sentenceValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YTheoryNIP.IntrinsicFormula.mapEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.transfer_edge_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.deltaFormula_discrete_on_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.muFormula_discrete_on_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.negPoint_negPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.edgeValue_negPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.IntrinsicSignClass' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.intrinsicDelta' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.intrinsicDelta_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.intrinsicDelta_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.intrinsicDelta_discrete' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.intrinsicMu' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.intrinsicMu_discrete' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.intrinsicMu_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.translate_uniformlyDefinable' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.translate_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.translateFormula_realize' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.intrinsicQuotient_sentence_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.quotientElementaryEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.OrderRelativization.relativize_formula_realize' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.OrderRelativization.mapRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.concreteQuotientIso' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.concreteOrderIso' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.interpretedOrder_models' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.IntrinsicFormula.orderElementaryEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
```
