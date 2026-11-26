# Corollary “Prime model”

The source is `cor:prime` in `../arxiv/v1alt/main.tex`, lines 1556–1588.
The adjacent distinction for the full space `Y` is at lines 1590–1592.
The SHA-256 of `main.tex` is
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.
The before and after SHA-256 manifests agree for all ten entries in `v1alt`, including the contents reached through the
bibliography symlink.

## Paper-to-Lean correspondence

The names below are relative to `YTheoryNIP`.

| Manuscript claim | Lean endpoint |
| --- | --- |
| Every real Banach model contains a closed separable elementary submodel | `BanachSkolem.subspace`, `subspace_closed`, `subspace_complete`, `subspace_separable`, `subspaceElementary`, `subspaceElementary_apply` |
| Apply Theorem 3.9 to that separable submodel | `PrimeModel.exists_presentation_of_separable`, using `Classification.exists_presentation` |
| The successor-chain inclusion restricts to the spaces with the least column omitted | `InitialCoordinateEmbedding.linearMap_leastColumn`, `OmittedInitial.elementary`, `OmittedInitial.elementary_commutes` |
| The omitted-column natural model models the theory and embeds elementarily into every model | `PrimeModel.primeSpace_models`, `PrimeModel.exists_primeEmbedding`, `PrimeModel.primeSpace_isPrime` |
| The intrinsic seminorm has zero kernel in the omitted-column natural model | `PrimeModel.primeSpace_q_zero_iff` |
| A Banach space admitting an elementary embedding into the omitted-column natural model is linearly isometric to it | `PrimeModel.unique_of_embedding` |
| Existence and uniqueness up to surjective real-linear Banach isometry | `PrimeModel.primeSpace_isPrime`, `PrimeModel.isPrime_iff` |
| The full concrete model is not prime | `PrimeModel.no_elementaryEmbedding_full`, `PrimeModel.full_not_prime` |

`PrimeModel.PrimeSpace` is `StepThree.Base ℕ`, the augmented two-coordinate
space with the least column omitted. The paper calls the least natural
index 1. Lean uses `0`. The theory is `IntrinsicFormula.theoryY`, the
complete theory of the full concrete `Y` in the pure rational Banach-ball
language. Sorts are the actual closed balls indexed by nonnegative rational
radii. The language has the scaled sort metrics, inclusions, zeros,
negation, addition and rational scalar multiplication.

The separable hull uses the closed witness hull in the continuous-logic
library. Approximate witnesses for the distance through a ball inclusion,
together with closedness, identify its sort at radius `r` with the exact
closed ball of radius `r` in the real Banach subspace. The theorem
`subspaceElementary_apply` identifies the elementary map with the
canonical inclusion on every sort. The ambient Banach space may have
arbitrary density. For a separable ambient space in any carrier universe,
`exists_presentation_of_separable` uses distances to a dense sequence to
shrink the carrier to `Type 0` before applying the existing classification.

The restricted coordinate embedding takes a linear order with a least
point, no greatest point, a successor operation, countability, and a proof that it models
`Th(ℕ,<)`. It commutes sort by sort with the verified full-space
successor-chain embedding and the two elementary omitted-column
inclusions. Existence composes this restricted embedding with the
classified model's base inclusion and the separable hull inclusion.

`exists_primeEmbedding` assumes a complete real normed space and a proof
of modelhood. `unique_of_embedding` assumes a complete real normed space
and an elementary rational-ball embedding into `PrimeSpace`. Modelhood
and separability follow from that embedding. Its preservation of intrinsic
`q` forces the Hilbert summand to be zero, and the induced elementary
embedding on interpreted orders is surjective by preservation of the
least point and immediate successor.

`IsPrime.{u,v} M` combines modelhood with the existence of an elementary
embedding into every complete real Banach model whose carrier is in
`Type v`. Both universes are arbitrary in `isPrime_iff`, which assumes a
complete real normed space `M : Type u` and concludes
`IsPrime.{u,v} M ↔ Nonempty (M ≃ₗᵢ[ℝ] PrimeSpace)`. Its forward direction
uses a universe lift of the prime space as the test target in `Type v`.

## Package build

Lean and Mathlib retain their existing v4.29.1 pins. The Mathlib revision
is `5e932f97dd25535344f80f9dd8da3aab83df0fe6`. From this package directory,
`lake build` exited 0 and reported:

```text
Build completed successfully (8375 jobs).
```

## Axiom audit

`lake env lean scripts/PrimeModelAxiomAudit.lean` exited 0. The script
prints the main signatures and audits 24 declarations. Every
`#print axioms` output listed exactly `propext`, `Classical.choice`, and
`Quot.sound` (with universe annotations enabled). The endpoints have no
placeholder dependencies or custom axioms.
