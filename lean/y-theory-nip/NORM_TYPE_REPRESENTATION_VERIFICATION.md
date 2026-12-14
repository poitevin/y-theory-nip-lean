# Weak limits and representation of bounded norm types

This milestone verifies `lem:weak-pair-limit` and
`prop:bounded-type-representation` in `../arxiv/v1alt/strong_separability.tex`
(lines 30–129 and 131–162). The SHA-256 of that file is
`92028bd46e1c4d681fcdd27eece6a6afa3a0f7d1a8023b5eb3489dd246100924`.
It is included in `main.tex`, whose SHA-256 is
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.

## Weak-pair limit

Names in this table are relative to `YTheoryNIP.WeakPairLimit`.

| Manuscript assertion | Lean endpoints |
| --- | --- |
| The sequence converges weakly to zero in the real coordinate Hilbert space | `WeaklyNull`, `weaklyNull_iff_weakSpace`, `WeaklyNull.norm_bounded`, `WeaklyNull.row_tendsto`, `WeaklyNull.col_tendsto` |
| Removing all pairs incident with a finite set preserves the limit of the seminorm | `qAvoid`, `eventually_q_le_qAvoid`, `tendsto_qAvoid` |
| Common subsequence for the seminorm and all four extrema | `Limits`, `exists_limits`, `extreme_true`, `extreme_false` |
| Boundedness and monotonicity of the four functions | `Limits.b_bounds`, `Limits.a_bounds`, `Limits.b_antitone`, `Limits.a_monotone` |
| One subsequence works for every translation, with the exact maximum in the paper | `profileQ`, `limitQ_eq_abs`, `exists_translated_limits` |

The lemma uses an arbitrary-universe countable linear order with a least
element and no greatest element. The [full-space proof](YTheoryNIP/WeakPairLimitFullSpace.lean)
gives `exists_fullSpace_translated_limits` on `StepThree.FullSpace I` as
in Lemma 3.18. It projects to `OmittedColumn.Space I` using `omitLeastColumn`.
The discarded column occurs in no ordered pair. Thus the projection preserves
the seminorm, the extrema and the translated values. The theorem
`weaklyNull_omitLeastColumn` supplies the weak convergence hypothesis for
`Limits.b_bounds` and `Limits.a_bounds`.

`InfiniteColumns I` is the subtype of columns with infinitely many
predecessors. For each pair of limits, Lean stores the upper bound at
`true` and the negative of the lower bound at `false`. The sign
conversion in `profileQ` gives precisely the four extrema in the
paper. When there are no infinite columns the real supremum over
that empty subtype contributes zero.

The finite-endpoint estimate uses the squared-norm bound on the number
of large coordinates in each copy of ℓ₂. A column with short initial
segment belongs to a fixed finite set. Otherwise there is an available
row with small coefficient outside the deleted set. Every row has
infinitely many columns above it, which allows replacement of a deleted
column. The shared subsequence comes from a compact countable product
of bounded real intervals. For the formula for translates, Lean uses
finite sets of coefficients above a tolerance. The proof estimates
pairs with zero, one, or two endpoints in these sets directly, then
lets the tolerance tend to zero. This gives the same maximum as the
finite-support and density argument in the paper.

## Bounded norm type representation

`YTheoryNIP.BoundedNormTypes.exists_profile_sequence` obtains pointwise
sequence convergence on the closed radius-one Banach ball. It uses a
countable dense set and the common Lipschitz bound in the evaluation
variable. `YTheoryNIP.WeakPairLimit.exists_weaklyNull_subsequence` uses
Riesz representation and sequential Banach–Alaoglu to extract a weakly
convergent subsequence. A further subsequence makes the norms of the
weakly null differences converge.

`YTheoryNIP.BoundedNormTypes.exists_representation` takes
`p ∈ pointwiseTypes (OmittedColumn.BanachSum I K)` and returns
`Nonempty (Representation p)`. Here `I : Type u` is countable, linearly
ordered, with a least element and no greatest element, and `K : Type v`
is a separable complete real Hilbert space. The two carrier universes
are independent. The theorem applies directly to the original coordinate
sum and needs no elementary-theory assumption on that sum. The record gives the vector `y`, the nonnegative
numbers `r₀` and `κ`, the four bounded monotone functions in signed
form, and the following exact assertions.

- `Representation.profile_eq` gives the paper's square-root expression
  on the original Banach unit ball, using the Hilbert norm of the full
  sum and the coordinate-only limit `profileQ`.
- `Representation.hilbert_bound` and `Representation.κ_bound` give
  the bounds `h(y)² + r₀² ≤ 1` and `κ ≤ √2 · r₀`.
- `Representation.b_bounds` and `Representation.a_bounds` bound
  the magnitude of each of the four functions by `r₀`.

## Original build and axiom audit

- `lake build` exited 0 with `Build completed successfully (8473 jobs).`
  Lean and Mathlib remain pinned to v4.29.1.
- `lake env lean scripts/NormTypeRepresentationAxiomAudit.lean` exited 0.
  It prints 13 signatures and audits 39 declarations. Of these, 37,
  including both manuscript endpoints, depend on
  `[propext, Classical.choice, Quot.sound]`. The other two depend only
  on `propext`. The audit found no placeholder dependencies or custom
  axioms.
- The before and after SHA-256 manifests for all ten `v1alt` entries
  matched, including the contents read through the bibliography symlink.
