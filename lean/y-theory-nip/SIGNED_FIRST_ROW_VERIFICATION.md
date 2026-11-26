# Uniform definability of the signed first row

Manuscript `../arxiv/v1alt/main.tex`, `cor:first-row-definable`, lines 1142–1182.
The SHA-256 of `main.tex` is
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.

The Lean statements are in `YTheoryNIP.IntrinsicFormula` and are exported
by `YTheoryNIP`. They use the pure rational Banach-ball language.
`UniformlyDefinable` gives, for every positive error tolerance, one
parameter-free formula in the same context with that uniform error in
all `SecondBallModel.{u}` models for any carrier universe `u`. Such a
model satisfies `theoryY` and carries completeness of the original metric
on its second ball. The ambient metric statements apply to any complete
real normed space `E : Type u` whose standard rational-ball structure models
`theoryY`.
There are no separability or classification hypotheses.

| Manuscript claim | Lean endpoints |
| --- | --- |
| The signed first row is the preimage of the first row in the quotient | `SignedFirstRow`, `signedFirstRowSet`, `mem_signedFirstRowSet_iff`, `signedFirstRowPredicate_definable`, `signedFirstRowPredicate_on_edge` |
| In the concrete space it is exactly the two signs of each first-row vector | `mem_concrete_signedFirstRowSet_iff` uses row `0` and columns strictly above it |
| The row is nonempty in every model | `signedFirstRowNonempty` transfers the nonemptiness sentence from the interpreted natural order |
| Intrinsic Hilbert distance to every edge is at most `R+1` | `firstRowHilbertPairDist_le` transfers the bound `h(x-e) ≤ R + h(e)` from the concrete model and uses the intrinsic unit norm of edges |
| Hilbert distance is the penalized edge infimum | `signedFirstRowHilbertDistance_eq_penalty` uses the manuscript's `R+2` penalty |
| Uniformly definable restricted infima and suprema | `signedFirstRowInf_eq`, `uniformlyDefinable_signedFirstRowInf`, `uniformlyDefinable_signedFirstRowSup` quantify an arbitrary uniformly definable predicate with the bound variable in `B₂` and the remaining variables in their original sorts |
| Uniformly definable Hilbert distance | `uniformlyDefinable_signedFirstRowHilbertDistance`, `signedFirstRowHilbertDistancePredicate_decode`, `signedFirstRowHilbertDistance_infDist`, `signedFirstRowHilbertDistance_ofBanach` |
| Uniformly definable Banach distance | `uniformlyDefinable_signedFirstRowBanachDistance`, `signedFirstRowBanachDistancePredicate_decode`, `signedFirstRowBanachDistance_infDist`, `signedFirstRowBanachDistance_ofBanach` |
| The signed first row is closed and is the zero set of both ambient distances | `isClosed_signedFirstRowSet`, `isClosed_signedFirstRowInBanach`, `isClosed_signedFirstRowInHilbert`, `signedFirstRowBanachDistance_zero_iff`, `signedFirstRowHilbertDistance_zero_iff` |

Lean's classical translation uses `falseValue` (numeric one) for a true
classical assertion. On edges the infimum gate `max (flip χ) P` is the
manuscript's `min(1, P + 1 - χ)`, since `χ` is zero or one there.
The previously verified supremum uses `min χ P`. The distance
predicates use restricted infima of the normalized pair distances.
The Hilbert penalty formula is proved separately as an exact identity.

Each distance predicate is on the original rational sort `B_R`, with
`R` any nonnegative rational, including zero. The Hilbert formula
forms the difference in `B_{R+2}` and divides the intrinsic Hilbert
norm by `R+3`. The Banach formula applies the two canonical inclusions
into `B_{R+2}` and uses that sort's normalization `boundary (R+2)`.
The decoding theorems undo these factors. The abstract Hilbert metric
statement for `B₂` uses `hilbertBallMetric`. On every `B_R` in a
standard Banach model the decoded distances are `Metric.infDist` to
the same signed vectors in the ambient recovered Hilbert and original
Banach metrics, respectively.

## Build and axiom audit

- `lake build` exited 0 with `Build completed successfully (8473 jobs).`
  Lean and Mathlib remain pinned to v4.29.1.
- `lake env lean scripts/SignedFirstRowAxiomAudit.lean` exited 0.
  All 35 `#print axioms` reports list exactly
  `[propext, Classical.choice, Quot.sound]`. The audit found no placeholders
  or custom axioms.
- The before and after SHA-256 manifests for all ten files in `v1alt`
  were identical.
