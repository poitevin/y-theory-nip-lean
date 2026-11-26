# Uniform approximation of formula values

## Source snapshot

The source is `unsettled/y_theory_nip/arxiv/v1alt/main.tex`, SHA-256
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.
The target is `lem:formula-approximation`. Its order-theoretic
dependency is `lem:gap-restriction`.

## Manuscript correspondence

| Manuscript claim | Lean endpoint |
| --- | --- |
| Initial and successive gaps determine the truncated gaps on a restriction | `TruncatedGaps.Match.restrict`, via `Match.before` and `Match.between` |
| Finite order formulas are controlled by a finite cutoff | `DiscreteOrderTheory.formula_has_bound`, applied with `TruncatedGaps.Match.orderMatch` |
| The resulting germ map is partial elementary on the matched labels | `ApproximationOrder.matches_internal` |
| An isometry of the invisible Hilbert part can match a finite tuple with the same Gram matrix | `exists_linearIsometryEquiv_of_gram_eq` |
| A tuple supported on matched labels has the same full Banach type if the corresponding coefficients and full Gram matrices agree | `PowerTupleType.formula_eq_of_coeff_gram` in the specific analytic ultrapower used for this proof |
| Pointwise norm, coordinate, and logical data transfer to that analytic ultrapower | `ApproximationPower.tendsto_formula`, `tendsto_gram`, `tendsto_row`, `tendsto_col`, `picture_snd_eq_of_tendsto` |
| Uniform approximation for arbitrary formulas | `FormulaApproximation.uniform_formula_approximation` |

Names in the table are relative to `YTheoryNIP`. The final endpoint
takes a formula of the pure rational Banach-ball language on a fixed
finite context and a positive real error. It supplies a positive real
tolerance and a positive natural cutoff. It then quantifies over all
pairs of finite sets of natural indices, their increasing bijection
as an order isomorphism, and two assignments on the actual closed
rational balls of concrete `Y`. Its data predicate has the two outside
coefficient bounds, initial and successive truncated gaps, corresponding
row and column coefficient differences, and every entry of the full
Hilbert Gram-matrix difference. A separate common upper radius
is unnecessary for the fixed finite context. The endpoint is uniform
in the finite sets, including empty sets, and accepts arbitrary
nestings of bounded quantifiers.

## Proof route

The proof reuses the concrete half-graph geometry and the analytic
Banach ultrapower from `norm_formula`. It uses the local rational-ball
comparison and the discrete and continuous back-and-forth machinery
from the earlier classification verification.

The order lemma uses zero-based indices. The initial gap at index
`a` is `a`. The truncated distance between any two named points
is obtained by splitting at an intervening point. The finite
successor-comparison bound comes from the existing discrete-order
back-and-forth, whose cutoff need only be finite for this argument.

As in the manuscript, hypothetical counterexamples at tolerances
`1/(n+1)` and cutoffs `n+1` are combined in a nonprincipal
ultrapower on the naturals. The finite order bijections extend to
permutations fixing zero. These permutations give a bijection of
the index germs. Its restriction to the labels eventually in the
designated finite sets is partial elementary. Outside those labels
the coefficients vanish, and on all labels the corresponding
coefficients agree.

The analytic presentation separates the least column as a scalar
Hilbert summand. Concrete coefficient comparisons also control that
scalar. The split picture preserves the full Hilbert Gram matrix,
including the components invisible to the coordinate seminorm.
Equal Gram matrices on the invisible subspace give an isometry by
a finite composition of reflections. Approximation by finite
positions inside the closed supported subspace and the existing
dense rational-ball back-and-forth then give equality for arbitrary
formulas in the ultrapower. This replaces the manuscript's use of
a common ultrapower of orders with named constants. The proof uses
the specific countable-index analytic ultrapower needed by the
approximation lemma. The manuscript's separate orbit lemma for
arbitrary auxiliary elementary extensions is outside this endpoint.

## Package build

Lean and Mathlib retain the v4.29.1 pins. The Mathlib revision is
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. From the package directory,
`lake build` exited 0.

```text
Build completed successfully (8436 jobs).
```

## Axiom audit

`lake env lean scripts/FormulaApproximationAxiomAudit.lean` exited 0.
Of 27 audited declarations, 22 depend only on `propext`,
`Classical.choice`, and `Quot.sound`, including the final
uniform approximation theorem. The remaining five depend only on
`propext` and `Quot.sound`. These are `TruncatedGaps.Match`,
`TruncatedGaps.Match.before`, `TruncatedGaps.Match.between`,
`TruncatedGaps.Match.restrict`, and `ApproximationOrder.permPower`.
The audit reports no placeholder dependencies or custom axioms.

## Manuscript integrity

The before and after SHA-256 manifests agree for all ten entries in
`v1alt`, including the contents reached through the bibliography symlink.
