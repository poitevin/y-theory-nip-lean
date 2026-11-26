# Corollary “Automorphisms of the index order”

The source is `cor:order-blocks` in `../arxiv/v1alt/main.tex`, lines
1786–1822. The SHA-256 of `main.tex` is
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.

## Paper-to-Lean correspondence

Names without a namespace prefix in the table are relative to
`YTheoryNIP.OrderBlockAutomorphisms`.

| Manuscript claim | Lean endpoint |
| --- | --- |
| Finite-interval blocks are preserved, and the order factor acts on the noninitial quotient | `SpectrumOrders.related_map_iff`, `SpectrumOrders.noninitialBlocksCongr`, `blockFactor`, `cor_order_blocks_order` |
| The initial natural-number block is fixed pointwise | `fixes_initial` |
| Each integer fiber map is a translation | `fiber_translation` |
| With shifts indexed by target blocks, the action is `(b,z) ↦ (σ b, z + a (σ b))` | `assemble_atBlock`, `cor_order_blocks_symm_apply`, `cor_order_blocks_at_symm_apply` |
| The action on shifts is inverse pullback and composition is the stated semidirect multiplication | `shiftAction_apply`, `mul_shift`, `mul_order`, `splitMulEquiv` |
| Each choice of origins is available in the convex-block coordinates | `coordinates`, `exists_originCoordinates`, `coordinatesAt_origin` |
| The shift topology is a product of discrete integer topologies, the order topology is pointwise convergence, and the action is continuous | `shifts_tendsto_iff`, `blockProduct_tendsto_iff`, `continuous_shiftAction`, `blockProductTopologicalGroup` |
| The normal form preserves convergence in both directions | `assemble_tendsto_iff`, `splitGroupIso`, `conjugation` |
| The topological group isomorphism for the original index order | `cor_order_blocks`, `cor_order_blocks_at` |

## Representations and exact hypotheses

The main endpoint assumes a linear order `I : Type u` in any universe
`u`, with an `OrderBot I` instance and a proof `ModelsNat I`. The least
point is guaranteed by that theory. The proof derives the absence of a maximum, the successor operation
and, via `OrderPresentation.exists_predecessor`, the needed predecessors
from `ModelsNat I`. It works without a countability assumption on the
carrier and also covers an empty noninitial block order.

`B_I` is `IndexBlocks.NoninitialBlocks I`. The output type is
`ContinuousMulEquiv (I ≃o I) (BlockProduct (NoninitialBlocks I))`.
`BlockProduct B` is Mathlib's semidirect product of
`Multiplicative (B → ℤ)` by `B ≃o B`. The `Multiplicative` wrapper gives
the additive shift group the notation expected by the semidirect product.
Under `toAdd`, the verified action is
`(shiftAction B σ a).toAdd c = a.toAdd (σ.symm c)`. The order
automorphism group uses composition, and its topology is pointwise
convergence with the underlying order given the discrete topology.
Those order-group instances are available through
`open scoped YTheoryNIP.AutomorphismGroup`.

`cor_order_blocks` uses the origins supplied by the existing
`IndexBlocks.decomposition`. For `cor_order_blocks_at hI o`, the input
`o : NoninitialBlocks I → ℤ` gives the integer coordinate of the desired
origin in each block before recentering. `exists_originCoordinates`
shows that every family of actual block points is represented this way.
`coordinatesAt_origin` shows that the new coordinates make those
points zero. The audited signatures are shown here with short names.

```lean
cor_order_blocks {I : Type u} [LinearOrder I] [OrderBot I]
    (hI : ModelsNat I) : (I ≃o I) ≃ₜ* BlockProduct (NoninitialBlocks I)
cor_order_blocks_at {I : Type u} [LinearOrder I] [OrderBot I]
    (hI : ModelsNat I) (o : NoninitialBlocks I → ℤ) :
    (I ≃o I) ≃ₜ* BlockProduct (NoninitialBlocks I)
```

For the inverse continuity, the image of `(b,0)` determines the block
image and the shift at that target. To recover the shift at an arbitrary
target `c`, the proof evaluates at the origin of the block that maps to
`c` under the limiting order automorphism. In the forward direction,
eventual agreement on the image of `b` and on the shift at that target
gives eventual agreement on the image of `(b,z)` for each `z`.
The convergence statements apply to arbitrary filters.

## Package build

Lean and Mathlib retain the v4.29.1 pins. The Mathlib revision is
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. From the package directory,
`lake build` exited 0.

```text
Build completed successfully (8473 jobs).
```

## Axiom audit

`lake env lean scripts/OrderBlockAutomorphismsAxiomAudit.lean` exited 0.
It prints the public signatures, checks the topological group instance,
and audits 36 declarations. Of these, 31 report
`propext`, `Classical.choice`, and `Quot.sound`. The four declarations
`shiftAction`, `shiftAction_apply`, `mul_shift`, and `mul_order` report
`propext` and `Quot.sound`. The declaration `atBlock_eq_iff` reports
only `Quot.sound`. There are no placeholder dependencies or custom axioms.

## Manuscript snapshot

For the universe generalization, all ten SHA-256 entries matched the
starting snapshot, including the bibliography contents through the
symlink. The verification made no writes to `v1alt` or to the shared
bibliography.

During the original Type 0 verification, all nine regular files in
`v1alt` had matching before and after hashes.
The `bibliography.bib` symlink in `v1alt` still points to
`../../../../settled/bibliography.bib`. The contents reached through
that symlink changed during the run.

| Path | Before SHA-256 | After SHA-256 |
| --- | --- | --- |
| `settled/bibliography.bib` | `30741181f65c4b168f386d19217ce942942bc15a39047d23d0d78a1c0888b3c9` | `68fd8af14233ca573474a5d9b656fda9228fbf73fb6047ac01b4f5daeae77ea9` |
