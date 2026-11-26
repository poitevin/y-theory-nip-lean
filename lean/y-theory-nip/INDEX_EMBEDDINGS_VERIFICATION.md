# Corollary “Elementary embeddings of countable index orders”

The source is `cor:index-embeddings` in `../arxiv/v1alt/main.tex`, lines
1824–1857. The SHA-256 of `main.tex` is
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.
The before and after SHA-256 manifests match for all ten entries in
`v1alt`, including the contents reached through the bibliography symlink.

## Paper-to-Lean correspondence

Unless qualified, names below are relative to `YTheoryNIP.IndexEmbeddingBlocks`.

| Manuscript claim | Lean endpoint |
| --- | --- |
| Every elementary embedding sends each finite successor of the least point to the corresponding successor | `map_initial_chain`, `maps_initial` |
| Relatedness by a finite interval is preserved and reflected | `related_iff_bounded`, `related_map_iff` |
| On the noninitial blocks an elementary map has an increasing block map and a source-indexed translation, with the entire target block as its image | `extract`, `extract_atBlock`, `range_block` |
| Every prescribed pair preserves all finite successor comparisons and therefore complete finite-tuple types | `DiscreteOrderTheory.sameType_of_preserves_bot_succ` |
| Each prescribed map is elementary | `DiscreteOrderTheory.elementaryOfPreservesBotSucc`, `splitEmbedding` |
| The forward and converse assignments are inverse | `splitEquiv`, `cor_index_embeddings`, `cor_index_embeddings_at` |
| The specified map has the displayed action on the original orders | `apply_initial`, `apply_block`, `at_apply_initial`, `at_apply_block`, `at_extract_block` |
| Theorem 3.13 lifts the map to the rational Banach balls and recovers its order data | `banachEmbedding`, `banachEmbedding_val`, `banachBlockMap_banachEmbedding` |

## Representations and exact hypotheses

The main endpoint takes `I : Type u` and `J : Type v` in independent
universes, with `LinearOrder` and `OrderBot` instances and proofs
`ModelsNat I` and `ModelsNat J`. The least point is
guaranteed by that theory. The convex-block coordinates derive the needed
successor, no-maximum, and predecessor facts from the theory.
The resulting equivalence is
`BlockMap (IndexBlocks.NoninitialBlocks I) (IndexBlocks.NoninitialBlocks J) ≃ ElementaryOrderMap I J`.
The classical first-order language has one binary relation interpreted as
strict order. The order result holds without countability hypotheses.
The Banach realization in `banachEmbedding` is a separate endpoint
with countable index orders in the package's `Type 0` rational
Banach-ball presentation.

`BlockMap B C` consists of `blocks : B ↪o C` and `shift : B → ℤ`.
With the coordinate orders from the convex-block decomposition and the
chosen origins, its action is `(b,z) ↦ (blocks b, z + shift b)`.
The shift is indexed by the source block. `cor_index_embeddings_at`
takes one family of origin coordinates for each order.
`OrderBlockAutomorphisms.exists_originCoordinates` proves that every
choice of actual block origins can be supplied this way. The action
theorems use the original carriers, with the order isomorphisms
`coordinatesAt` specifying the points of each original block.
In the chosen coordinates, `at_apply_initial` fixes the natural
position, `at_apply_block` gives the displayed integer shift, and
`at_extract_block` gives that formula for the data extracted from an
arbitrary elementary embedding.

An elementary embedding preserves the comparisons of all finite successor
offsets. Two ordered points lie in the same block exactly when the upper
point is bounded by a finite successor offset of the lower. This yields
both directions of finite-interval preservation, including distinct
blocks. On each integer block, commuting with successor and integer
induction give the translation formula. Evaluation at the origin
determines the block image and the shift, which proves uniqueness.

In the converse, the concrete map is increasing, preserves the least point,
and commutes with successor. The finite back-and-forth proof of
`DiscreteOrderTheory` then preserves the complete type of each finite tuple,
with the least point named in the comparisons. The least-point,
order, and cover formulas have the same semantics in both carrier
universes. The finite back-and-forth therefore makes the prescribed
map elementary in the pure order language. Theorem 3.13 is used after this
order-language argument. Its converse constructs the same positive
coordinate map between `BanachSum I ZeroHilbert` and
`BanachSum J ZeroHilbert` on every closed rational ball. Its uniqueness
theorem shows that recovering the interpreted order from that Banach map
returns the original block data. Each zero-Hilbert presentation is
isometric to the omitted-column coordinate space via `StepThree.baseEquiv`.

## Package build

Lean and Mathlib retain the v4.29.1 pins. The Mathlib revision is
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. From the package directory,
`lake build` exited 0.

```text
Build completed successfully (8473 jobs).
```

## Axiom audit

`lake env lean scripts/IndexEmbeddingsAxiomAudit.lean` exited 0.
It prints 13 signatures with universe levels and audits 31 declarations. Of these,
27 report `propext`, `Classical.choice`, and `Quot.sound`.
The three declarations `shiftedMap`, `shiftedMap_initial`, and
`shiftedMap_atBlock` report `propext` and `Quot.sound`.
The type `BlockMap` reports only `propext`. There are no placeholder
dependencies or custom axioms.
