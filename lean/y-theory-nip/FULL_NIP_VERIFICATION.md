# Determined subsets and the full NIP theorem

## Source snapshot

The source is `unsettled/y_theory_nip/arxiv/v1alt/main.tex`, SHA-256
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.
The targets are `prop:determined-subsets` and `thm:main`. Their formula
approximation input is the earlier verified `lem:formula-approximation`.

## Paper-to-Lean correspondence

Endpoint names in the table are relative to `YTheoryNIP`.

| Manuscript claim | Lean endpoint |
| --- | --- |
| Only boundedly many large coordinates occur in a bounded tuple | `NIPCoordinateData.card_largeTuple_le`, using the coordinate-counting theorem from `norm_formula` |
| Polynomially many relative positions preserve the required truncated gaps | `RelativeGapCode.card_code_le`, `RelativeGapCode.exists_match` |
| Polynomially many classes give uniform control of mixed Hilbert inner products | `HilbertEvaluationCover.hilbert_code`, `HilbertEvaluationCover.card_code` |
| Each parameter class determines at most one subset between the two thresholds | `NIPPatterns.card_determined_le_of_code` |
| Polynomial bound on the number of determined subsets | `DeterminedSubsets.determined_subsets_polynomial` |
| Fixed-gap finite patterns in a model transfer to the concrete model at narrowed thresholds | `FiniteIPTransfer.transfer_finite_pattern` |
| Uniform finite IP bound across all models of the theory | `FullNIP.uniform_finite_ip_bound` |
| The complete pure rational Banach-ball theory of the concrete space is NIP | `FullNIP.theoryY_nip` |

The counting statement takes any formula in a context of length `m+k`
and real thresholds `r < s`. The first `m` variables are rows and the
remaining `k` are parameters. Each variable stays in its own actual
closed rational ball sort. The constants are natural numbers depending
on the formula and thresholds, with the context included in the
formula's type. For any family indexed by `Fin n`, Lean counts the
finite sets of indices for which one parameter gives values at least
`s` on that set and at most `r` on its complement. Both tuple
lengths and the size of the row family may be zero.

## Proof route

For a fixed tolerance and truncation cutoff from the uniform
approximation lemma, the code records relative positions, bounded
coefficient and parameter Gram-matrix meshes, and mixed inner-product
classes. The relative-position proof protects a bounded neighborhood
of each base index and an initial interval. Any mixed gap whose length
is below the cutoff has its parameter endpoint in the protected set,
where its exact position is recorded. Pairwise parameter gap
truncations are stored in a factor whose cardinality depends only on
the support bound and the cutoff. Padded labels can repeat zero.
The resulting order isomorphism fixes the base, pairs the labels, and
preserves the needed truncated gaps of the union.

For the Hilbert estimate, the proof uses signed fixed-size corrections
along test vectors. A residual with a correlation larger than half the
target precision can be reduced by a fixed positive amount in squared
norm. The number of corrections depends only on radius and precision.
Their codes have cardinality `(2*N+1)^D` for `N` test vectors and the
fixed correction bound `D`. Two vectors with the same code differ by
at most the target precision in all their test inner products. This
gives the covering bound used by the proposition through code fibers,
without the volume estimate in the manuscript's projection proof.

To pass from the counting statement to NIP, a finite pattern is
packaged in one sentence. It takes the infimum over the simultaneous
row and parameter assignments of the maximum of all threshold
violations. A model realizing the pattern gives this sentence value
zero. Agreement with the complete theory of the concrete model gives
an approximate witness there for the whole finite pattern. The
exponential-versus-polynomial lemma from `norm_formula` now bounds
every such pattern uniformly, and an infinite IP witness would violate
that bound. The theorem allows arbitrary carrier universes in the
rational-ball models.

The [manuscript checklist](MANUSCRIPT_VERIFICATION.md#exact-relative-positions-and-hilbert-net)
also records the standalone endpoints for the exact three-data partition
and the net with centers in the evaluation image.

## Package build

Lean and Mathlib retain the v4.29.1 pins. The Mathlib revision is
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. From the package directory,
`lake build` exited 0.

```text
Build completed successfully (8448 jobs).
```

## Axiom audit

`lake env lean scripts/FullNIPAxiomAudit.lean` exited 0. All 24 audited
declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound`. No placeholder dependencies or custom axioms were reported.

## Manuscript integrity

The before and after SHA-256 manifests agree for all ten entries in
`v1alt`, including the contents reached through the bibliography symlink.
