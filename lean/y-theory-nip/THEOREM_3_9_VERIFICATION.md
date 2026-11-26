# Theorem 3.9, classification of separable models

The source is `thm:separable-classification` in
`../arxiv/v1alt/main.tex`, lines 1308–1494. The SHA-256 of `main.tex`
is `0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.

## The elementary embedding

The manuscript obtains the embedding at the start of Step 1 by applying
metric Keisler–Shelah to obtain isomorphic ultrapowers. The Lean proof
constructs the needed embedding (M → Y^𝒰) directly by the elementary
diagram argument.

`YTheoryNIP.ElementaryUltrapower.exists_elementaryEmbedding` applies to two
separated continuous-logic structures in independent carrier universes
with equal sentence values. The forward coordinate proof uses Type 0. The index set of the ultrafilter is the type of all sortwise choices of
target values for names of source elements. For any finite list of formulas
evaluated on source tuples, the proof enumerates their distinct sorted names in
one finite context. The existential closure of the maximum error formula has
value zero in the source. Elementary equivalence transfers that value to the
target and supplies arbitrarily close simultaneous approximations there.
The source formula-value profile therefore lies in the closure of the target
profiles. An ultrafilter on the name assignments converges to that profile.
Łoś's theorem in the completed reduced product yields exact formula-value
agreement, which the continuous-logic library packages as an elementary
embedding.

`YTheoryNIP.Classification.exists_analyticEmbedding` uses
`Theory.elementarilyEquivalent_of_models_completeTheory` to apply this argument
to the standard rational Banach-ball structures of (M) and (Y).
`BanachBallPower.ballPowerIso` carries the result into the analytic Banach
ultrapower, using the same ultrafilter. The target type is exactly
`StepOne.analyticPowerPre U`. The embedding theorem itself only requires
a real normed space at `Type` whose rational-ball structure models `theoryY`.

## Classification endpoints

| Manuscript claim | Lean endpoint |
| --- | --- |
| Step 1 starts with an elementary embedding in the pure rational Banach-ball language | `Classification.exists_analyticEmbedding`, applied in `Classification.exists_presentation` |
| Steps 1 and 2 recover the index order and the Hilbert summand | `StepOne.stepOne`, `StepTwo.stepTwo`, and `Classification.exists_presentation` |
| Step 3 makes every concrete sum a separable model | `Classification.Presentation.models` and `Classification.Presentation.space_separable` |
| The inclusion with zero Hilbert coordinate is elementary | `Classification.Presentation.baseElementary` and `Classification.Presentation.baseElementary_apply` |
| Step 4 classifies isometries by the order and Hilbert dimension | `Classification.Presentation.isometry_iff`, by `StepFour.stepFour` |
| The unconditional classification in both directions | `Classification.theorem3_9` for Type 0, `Classification.theorem3_9_original` for the original carrier |
| The zero-summand inclusion into the original model | `Classification.Presentation.baseElementaryOn` and `baseElementaryOn_apply` |
| The isometry criterion on two original models | `Classification.isometry_iff_intrinsic` |

`Classification.theorem3_9` takes a real normed space `M : Type` with
`CompleteSpace M` and `TopologicalSpace.SeparableSpace M`. It proves that
the standard pure rational Banach-ball structure of `M` models `theoryY`
if and only if there is a `Classification.Presentation` whose space is
surjectively real-linearly isometric to `M`. The presentation bundles a
countable linear order satisfying `OrderPresentation.ModelsNat` and a
complete separable real Hilbert space at `Type`, including the zero space.
Its `Space` is `OmittedColumn.BanachSum` using the canonical least point.

For the forward direction, Step 2's recovered columns are a subtype of the
ambient ultrapower order. The assembly identifies that subtype with the
columns above the least point of the recovered order, then reindexes the
Hilbert coordinates and checks the seminorm via the cell bijection.
It also verifies that placing the augmented norm on the whole Hilbert sum
gives the same norm as placing it on the coordinate summand first. The
resulting isometry composes with `StepTwo.forwardIsometry`.

## Original model carriers

`Classification.theorem3_9_original` takes a complete separable real normed
space `E : Type u` for arbitrary `u`. It is a biconditional between modelhood
of the original rational-ball structure and existence of a presentation
`P`, a surjective real-linear isometry `e : P.Space ≃ₗᵢ[ℝ] E`, and an
elementary embedding on the actual balls from `P.Base` into `E`.
For every nonnegative rational radius and every point `x` of that ball,
the embedding sends `x` to `e (x, 0)` in the coordinate representation.
The proof transports classification from an isometric Type 0 copy of
the separable carrier. The presentation parameters lie in Type 0.
The transported map is given by `Presentation.baseElementaryOn`, whose
pointwise action is `Presentation.baseElementaryOn_apply`. The converse
uses modelhood of the presentation, supplied by `Lemma37.stepThree`,
and formula preservation by the surjective isometry.

`Classification.isometry_iff_intrinsic` takes complete separable real
normed spaces `E : Type u` and `F : Type v` in independent universes,
with modelhood proofs for both original rational-ball structures. It
equates existence of a surjective real-linear isometry with the
conjunction of an isomorphism of the actual interpreted strict orders
and equality of the Hilbert-basis cardinals of the intrinsic kernels
of `q`. Lean uses `Cardinal.lift.{v}` on the source cardinal and
`Cardinal.lift.{u}` on the target cardinal to compare them in the
same universe. `StepFour.interpretedOrderIso` and `StepFour.kernelIso`
prove the forward direction on the original carriers. For the converse,
`HilbertDimension.nonempty_iso_iff_lift` yields a Hilbert isometry of
the original kernels. Transporting it and the order isomorphism
through the two presentations lets `StepFour.intrinsic_isometry_iff`
construct the Banach isometry, which is then carried back to the given
models. The Type 0 forward coordinate proof and the existing Type 0
public theorem are also available.

## Build

The pinned Lean and Mathlib versions are `v4.29.1`. The Mathlib manifest
revision is `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.

`lake build` exited 0 with `Build completed successfully (8473 jobs).` and no warnings.

## Axiom audit

Both commands exited 0. Every audited declaration reported
`[propext, Classical.choice.{u}, Quot.sound.{u}]`.

| Command | Signatures | Axiom reports |
| --- | ---: | ---: |
| `lake env lean scripts/ClassificationAxiomAudit.lean` | 19 | 21 |
| `lake env lean scripts/StepFourAxiomAudit.lean` | 6 | 30 |

The audits cover the original-carrier classification, the prescribed
elementary inclusion and its action, the mixed-universe isometry
criterion, and the supporting Hilbert dimension and kernel results.
There were no project axioms or placeholder dependencies.

## Source snapshot

All ten SHA-256 checks against the starting snapshot passed, including the
bibliography target through its symlink. The manuscript directory was read-only
throughout the verification.
