# Theorem 3.13 — Elementary embeddings of separable models

The [manuscript audit](MANUSCRIPT_VERIFICATION.md#banach-coordinate-maps-on-the-original-carriers)
records the carrier-universe update and the corresponding build and axiom audit.


The source is `thm:embedding-normal-form` and its coordinate-map definition in
`../arxiv/v1alt/main.tex`, lines 1596–1711. The SHA-256 of `main.tex` is
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.
All ten entries in `v1alt`, including the contents reached through the
bibliography symlink, have matching before and after SHA-256 checksums.

## Lean endpoints

All names in the table are relative to `YTheoryNIP`.

| Manuscript claim | Lean endpoint |
| --- | --- |
| The Hilbert coordinate map sends each row or column basis vector to its image | `ElementaryCoordinateEmbedding.coordinateMap_row`, `ElementaryCoordinateEmbedding.coordinateMap_col` |
| Recover an elementary index map by taking the successor order isomorphisms to the first-row tails | `ElementaryCellMap.tail`, `ElementaryCellMap.recoverOrder`, `ElementaryCellMap.recoverOrder_succ`, `ElementaryCellMap.recoverOrder_on_tail` |
| The two recovered first-row parameters fix the image of every off-first-row cell, including when they coincide | `ElementaryCellMap.cell_eq`, `EmbeddingNormalForm.graphMap_cell` |
| An elementary Banach embedding preserves the Hilbert inner product and acts on all positive pairs by a common sign | `EmbeddingNormalForm.recoveredHilbertMap`, `EmbeddingNormalForm.globalSign_pair` |
| The pairs span the visible space densely by averaging and subtraction | `EmbeddingNormalForm.pairVector_dense`, `EmbeddingNormalForm.recoveredHilbertMap_visible` |
| The action on the Hilbert summand is the restriction to the intrinsic kernel of `q` | `EmbeddingNormalForm.kernelMap`, using `StepFour.recover_q_zero_iff` |
| The given embedding has the displayed form on every rational ball | `EmbeddingNormalForm.forward_val`, `EmbeddingNormalForm.Data.linearMap_val` |
| The displayed triple is unique | `EmbeddingNormalForm.data_unique`, `EmbeddingNormalForm.theorem3_13` |
| The canonical coordinate map with fixed Hilbert summand preserves formulas | `ElementaryCoordinateEmbedding.exists_diagonalPosition`, `ElementaryCoordinateEmbedding.isElementary`, `ElementaryCoordinateEmbedding.elementary`, `ElementaryCoordinateEmbedding.elementary_val` |
| The map on the Hilbert component is elementary by Lemma 3.8, and a coordinate sign is a Banach automorphism | `EmbeddingNormalForm.hilbertElementary`, `EmbeddingNormalForm.hilbertElementary_val`, `EmbeddingNormalForm.signAutomorphism`, `EmbeddingNormalForm.signAutomorphism_val` |
| Every triple gives the prescribed elementary map, and the correspondence is bijective | `EmbeddingNormalForm.converse`, `EmbeddingNormalForm.converse_val`, `EmbeddingNormalForm.converse_bijective` |

The language is the pure rational Banach-ball language of Theorem 3.9. Its
structure on a real Banach space is `banachModel`, with the actual closed balls
of nonnegative rational radii. `OmittedColumn.BanachSum I K` is the augmented
norm on the Hilbert sum of the two coordinate spaces and `K`.
`Data I J K K'` bundles an elementary embedding of strict orders in
Mathlib's first-order language, a real sign with proof that it is `1` or
`-1`, and a real-linear Hilbert isometry `K →ₗᵢ[ℝ] K'`.
The three fields give the linear map on an input `(z,k)` by
`(ε • coordinateMap f z, V k)`.

`theorem3_13` takes countable linear orders `I` and `J`,
with instances for the least element, no maximum, and successor, and
proofs `ModelsNat I` and `ModelsNat J`. The order instances follow from the
complete order theory. It takes complete separable real Hilbert spaces
`K` and `K'`, including the zero space, and a given elementary
rational-ball embedding `Φ`. It concludes `∃! d : Data I J K K'` such that
`(Φ r x).val = d.linearMap x.val` for every nonnegative rational radius
`r` and every element `x` of that closed ball. The four carrier universes
are independent. The combined bijectivity theorem has the same
order and Hilbert space hypotheses and quantifies over the elementary
embeddings as its codomain. In the standalone converse, `converse` and
`converse_val` take countable linear orders with least points and no
maximum, complete real Hilbert spaces with separable target `K'`, and a
triple `d` supplying the elementary order map. The fixed-summand
`ElementaryCoordinateEmbedding.elementary` only needs a real inner
product space `K` at this stage. `data_unique` proves injectivity of
the underlying real-linear map construction for any two triples.

The order embedding recovers the least point by its first-order definition.
On the tail, it agrees with the first-row column map since this map
preserves covers. Off the first row, the recovery formula includes the
least-element condition defining the row parameter. Hilbert inner-product
preservation forces equal signs for incident cells. Connecting each cell
through the first-row cell in its column gives the common sign. The
first-row averages have Hilbert error `1 / √n`, and subtraction then
recovers both coordinate families. The proof of uniqueness also checks
the displayed maps directly on the row axes and on the Hilbert summand.

## Finite back-and-forth in the converse

The manuscript uses a common-ultrapower isomorphism of the orders with
named constants. Lean uses finite positions in the two index ultrapowers
over a nonprincipal ultrafilter on `ℕ`. For any finite tuple `a` in `I`,
elementarity and Łoś give the same complete order type to the diagonal
tuples `a` and `f ∘ a`. Finite swaps extend the prescribed label matches to
the auxiliary bijection required by a position, while fixing the least
label. The existing extensions of Lemma 3.7 then apply to this position on
either side.

The two closed-ball embeddings use the same Hilbert summand. The partial
relabelings act as the identity on its Hilbert ultrapower. For a finite
tuple of ball elements with finite visible support, a single starting
position is chosen to contain the union of their coordinate labels. Its
relabeling acts on the diagonal tuple by the specified map and preserves
the augmented norm there. The dense back-and-forth transfers the
evaluation of each formula between these matched tuples. The analytic
and logical ultrapower comparison transfers the equality back to the
original models. Density of the finite-support subspace inside *each
closed rational ball*, followed by continuity of formula evaluation and
of the map on assignments, proves the equality for arbitrary ball
elements.

Finally, the range of the Hilbert isometry is complete. Its orthogonal
complement in the target Hilbert summand is complete and separable, so
Lemma 3.8 applies to the canonical inclusion before the orthogonal
decomposition is transported to the target. The sign automorphism
preserves both summands of the augmented norm. The value equations
certify the composite on each ball.

## Package build

Lean and Mathlib retain the v4.29.1 pins. The Mathlib revision is
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. From this package directory,
`lake build` exited 0.

```text
Build completed successfully (8379 jobs).
```

## Axiom audit

`lake env lean scripts/EmbeddingNormalFormAxiomAudit.lean` exited 0.
The script prints the public signatures and audits 57 declarations.
Of these, 56 report exactly `propext`, `Classical.choice`, and
`Quot.sound`. The type alias
`ElementaryCoordinateEmbedding.ElementaryOrderMap` reports
`propext` and `Quot.sound`. The forward, uniqueness, and converse
endpoints have no placeholder dependencies or custom axioms. The
countability, Hilbert space, and order hypotheses listed above are
the hypotheses of the completed result.
