# Corollary: Separable spectrum

The source is `cor:separable-spectrum` in `../arxiv/v1alt/main.tex`, lines
1527–1554. The SHA-256 of `main.tex` is
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.

## Paper-to-Lean correspondence

All names in the table are relative to the namespace `YTheoryNIP`.

| Manuscript claim | Lean endpoint |
| --- | --- |
| A discrete linear order with a least point, no greatest point, and the specified immediate neighbors satisfies the complete theory of `(ℕ,<)` | `DiscreteOrderTheory.modelsNat_of_discrete` |
| The lexicographic order `I_B` models this theory and has noninitial block order `B` | `SpectrumOrders.sum_modelsNat`, `SpectrumOrders.blockOrderOfSum` |
| An order isomorphism preserves the finite-interval quotient, fibers, and noninitial block order | `SpectrumOrders.related_map_iff`, `SpectrumOrders.blockOrderCongr`, `SpectrumOrders.blockCongr`, `SpectrumOrders.noninitialBlocksCongr` |
| The countable coding order has exactly the prescribed ordered nonsingleton blocks, and their sizes recover the subset of the naturals | `SpectrumCoding.codeCountable`, `SpectrumCoding.markedOrderIso`, `SpectrumCoding.markedBlockSize`, `SpectrumCoding.subset_eq_of_orderIso` |
| The coded orders give continuum many distinct isometry classes by Theorem 3.9 | `SeparableSpectrum.codedPresentation`, `SeparableSpectrum.codedClass_injective`, `SeparableSpectrum.continuum_le_spectrum` |
| Hilbert dimensions in the classification are at most countable | `HilbertDimension.dimension_le_aleph0` |
| There are at most continuum many isometry classes | `SeparableSpectrum.spectrum_le_continuum` |
| The spectrum has cardinality `2 ^ ℵ₀` | `SeparableSpectrum.separable_spectrum` |

The proof of the order-theoretic prerequisite uses finite back-and-forth
on successor offsets between named points, with the least point always
named. Its comparison budget increases from `N` to `2 * N + 2` under a
quantifier. This proves the elementary-equivalence conclusion used by the
corollary from `lem:ord`. In the coding order, the rational summands
provide intervening points, so any cover step stays in a single marked
finite chain. The finite-path characterization from `IndexBlocks` then
identifies the nonsingleton classes.

For the upper bound Lean codes the countable order of noninitial blocks
by its non-strict relation on a subset of `ℕ`, with the diagonal encoding
the domain. An isomorphism of coded block orders induces an isomorphism
of the full index orders by `IndexBlocks.decomposition_modelsNat`. The
Hilbert dimension is coded by a natural number for finite dimension or
one extra value for `ℵ₀`. The cardinal estimate uses the product of these
two code spaces.

`SeparableSpectrum.Spectrum` is the quotient of
`Classification.Presentation` by existence of a surjective real-linear
Banach isometry of the presented spaces. Theorem 3.9 guarantees that this
represents all models in the package's `Type 0` rational Banach-ball
language. `SeparableSpectrum.modelClass_eq_iff` proves that two separable
models give the same quotient class exactly when they are linearly
isometric, and `SeparableSpectrum.modelClass_presentation` proves that
each quotient representative is realized by its presented model. The
quotient itself is at `Type 1`, so the final equality is in
`Cardinal.{1}`. The continuum on this universe is the lift of
`#(Set ℕ)`.

## Build

Lean and Mathlib are pinned to `v4.29.1`. The Mathlib manifest revision
is `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.

```text
$ lake build
✔ [8367/8370] Built YTheoryNIP.SpectrumCoding (4.9s)
✔ [8368/8370] Built YTheoryNIP.SeparableSpectrum (5.5s)
✔ [8369/8370] Built YTheoryNIP (4.4s)
Build completed successfully (8370 jobs).
```

The command exited with status 0.

## Axiom audit

`lake env lean scripts/SeparableSpectrumAxiomAudit.lean` exited with
status 0. All 23 `#print axioms` commands reported exactly
`[propext, Classical.choice.{u}, Quot.sound.{u}]`. The audit found no
`sorryAx` or custom axioms. The script prints the main signatures with
universe levels.

## Source snapshot

All ten SHA-256 checks against the starting snapshot passed, including the
shared bibliography through its symlink. The `v1alt` directory was
read-only throughout the verification.
