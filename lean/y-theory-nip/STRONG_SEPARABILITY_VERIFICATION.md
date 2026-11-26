# Strong separability of bounded norm types

## Source snapshot

The result is `thm:strong-types` in
`unsettled/y_theory_nip/arxiv/v1alt/strong_separability.tex`, together with
the two examples at the end of that file. The relevant SHA-256 hashes are

| Source | SHA-256 |
| --- | --- |
| `strong_separability.tex` | `92028bd46e1c4d681fcdd27eece6a6afa3a0f7d1a8023b5eb3489dd246100924` |
| `main.tex` | `0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297` |

## Paper-to-Lean correspondence

The entries in this table are in `YTheoryNIP.StrongSeparability`.

| Manuscript claim | Lean endpoint |
| --- | --- |
| (a) Strong separability iff the order of the noninitial blocks is scattered | `strong_types_criterion` |
| (b) Scatteredness of the blocks iff scatteredness of the original order, and iff countability of the initial segments of the block order | `strong_types_orders` |
| (c) A rational copy in the block order gives a continuum-sized family with every distinct pair at distance at least `Real.sqrt 3 - Real.sqrt (3 / 2)` | `strong_types_separation` |
| All three conclusions on given coordinate carriers in independent universes | `strong_types_coordinates` |
| Criterion on the carrier of a separable model of the rational-ball theory | `strong_types_classified`, using `strong_types_criterion_of_isometry` |
| Separated continuum family on the original carrier of any isometric presentation | `strong_types_separation_of_isometry` |
| The concrete space `Y` has strongly separable bounded norm types | `concrete_strong` |
| A separable elementary extension of `Y` has the same continuum-sized separated family | `concrete_exists_separated_extension` |

The first three endpoints take `P : Classification.Presentation`. Such a
presentation supplies a countable linear order `P.Index` modeling
`Th(ℕ,<)` and a complete separable real Hilbert space `P.Hilbert`,
which can be zero. The augmented real Banach norm is the one on
`P.Space = OmittedColumn.BanachSum P.Index P.Hilbert`. The required
least point and absence of a greatest point follow from the order theory.
The separation endpoint additionally takes
`ℚ ↪o IndexBlocks.NoninitialBlocks P.Index`. It returns a Lean embedding
`ℝ ↪ BoundedNormTypes.Types P.Space`, the pairwise bound, and a proof that
the cardinality of its image is `𝔠`. Using all real cuts gives the same
bound as the manuscript's irrational cuts, since the test uses a rational
strictly between the cuts.

The endpoint `strong_types_classified` takes a complete separable
real Banach space `M : Type u` for arbitrary `u` and `Theory.Models theoryY (banachModel M)`. It obtains
a presentation and a surjective real-linear isometry onto `M` from the
unconditional classification and transports the criterion through the
isometry of type spaces. The elementary embeddings used in this proof and
in the extension example use the pure rational Banach-ball language on
the actual closed balls. The extension example constructs the presentation
with index order `ℕ + (ℚ ×ₗ ℤ)` in order-sum notation, and Hilbert space
`ℝ`. Its elementary embedding is the initial-chain map transported by
`StepThree.fullIso`.

The direct `strong_types_coordinates` endpoint assumes
`I : Type u` is a countable linear order with a least point and
`ModelsNat I`, and `K : Type v` is a complete separable real
Hilbert space. It returns the criterion, both order equivalences, and
the quantitative family in `Types (BanachSum I K)`. To use the
classified presentation, the proof picks a Type 0 copy of the countable
order and realizes a copy of the Hilbert summand as a subspace of
`ℓ₂(ℕ)`. The coordinate relabeling and Hilbert isometry give a
surjective linear isometry of the augmented norms.
`BoundedNormTypes.typesIso` transports profiles across the two
carrier universes. `typesIso_apply` computes the transport by
evaluation at the image of the original unit-ball point.
The transported family retains the pairwise lower bound and its
image has cardinality exactly continuum.

`BoundedNormTypes.pointwiseTypes` takes product-topology closure of
`x ↦ ‖x + y‖` for `y` in the closed rational ball of radius 1.
`BoundedNormTypes.pointwiseTypes_range` puts that closure inside
`[0,2]^{B_M}`, and `BoundedNormTypes.exists_boundedProfile` identifies
every such function with a bounded continuous function. The metric on
`BoundedNormTypes.Types` is the supremum metric, with its explicit formula
in `BoundedNormTypes.dist_eq_uniform`. An initial segment in (b) is a
`LowerSet`, including the empty and full sets.
`ScatteredOrders.scattered_iff_countable_cuts` proves the countable-order
fact directly. An uncountable family of cuts can be split recursively on
coordinates into two uncountable subfamilies, producing a countable dense
suborder without endpoints. A rational copy gives distinct initial segments
by cutting at real numbers. `ScatteredOrders.scattered_blocks_iff` proves
the equivalence with scatteredness of the original order.

## Proof route

For the upper bound, `BoundedNormTypes.realize_ultrapower` realizes a
pointwise closure point in the unit ball of an analytic ultrapower.
`BoundedNormTypes.realize_presentation` takes a separable elementary hull
containing the diagonal base and the realizer, using the analytic-to-logical
comparison, and classifies the hull. `CountableIndexExtension.exists_factor`
uses the verified normal form for elementary order embeddings to place
every such extension over the base in one countable index order. Its
noninitial blocks are indexed by `LowerSet B ×ₗ ℚ` with `B` the original
block order. Each new block goes in the fiber of its cut on the base
blocks. A base block is at coordinate zero in the fiber of its strict
initial segment. This choice lets the embedding factor over the fixed
base map.

`NormTypeEnvelope.exists_elementary_factor` uses Theorem 3.13 to lift that
factorization. Its sign cancels the embedding's sign and its Hilbert map
extends the base inclusion by embedding the orthogonal complement of the
base Hilbert image into one copy of `ℓ₂(ℕ)`. The equality of composites is
an equality of elementary embeddings on every rational ball.
`NormTypeEnvelope.separable_types` puts all the types in the
1-Lipschitz image of one separable unit ball. This uses classification and
the embedding theorems in place of the manuscript's weak-limit formula and
monotone-function parameterization. The auxiliary
`lem:weak-pair-limit` and `prop:bounded-type-representation` have no
Lean endpoints in this verification. The later
[representation verification](NORM_TYPE_REPRESENTATION_VERIFICATION.md)
proves both statements separately.

For the lower bound, `NormTypeSeparation.test_norm` computes the two
norms of the sum of a scaled row and a scaled column. The value is
`√3` when the row index precedes the column and `√(3/2)` otherwise.
`NormTypeSeparation.cutType` takes a pointwise cluster type along
rationals approaching a real cut from below, using a free ultrafilter
and compactness of the product cube. Testing at a rational between
two cuts yields `NormTypeSeparation.cutType_separated`. In any
separable metric space disjoint nonempty open balls form a countable
family, giving the necessity in (a).

## Package build

Lean and Mathlib retain the v4.29.1 pins. The Mathlib revision is
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. From the package directory,
`lake build` exited 0.

```text
Build completed successfully (8473 jobs).
```

## Manuscript integrity

The before and after SHA-256 manifests agree for all ten entries in
`v1alt`, including the contents reached through the bibliography symlink.

## Axiom audit

`lake env lean scripts/StrongSeparabilityAxiomAudit.lean` exited 0.
The script prints 17 endpoint signatures and audits 52 declarations.
Of these, 50 report `propext`, `Classical.choice`, and `Quot.sound`,
including the main endpoints in the table. The two definitions
`ScatteredOrders.Scattered` and `CountableIndexExtension.BlockEnvelope`
report only `propext`. No declaration reports a placeholder dependency
or custom axiom.
