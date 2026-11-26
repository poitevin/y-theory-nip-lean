# Corollary “Automorphism group”

The [manuscript audit](MANUSCRIPT_VERIFICATION.md#banach-coordinate-maps-on-the-original-carriers)
records the carrier-universe update and the corresponding build and axiom audit.


The source is `cor:automorphism-group` in `../arxiv/v1alt/main.tex`, lines
1757–1784. The SHA-256 of `main.tex` is
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.
The before and after SHA-256 manifests match for all ten entries in
`v1alt`, including the contents reached through the bibliography symlink.

## Paper-to-Lean correspondence

The names in the table are relative to `YTheoryNIP.AutomorphismGroup`.

| Manuscript claim | Lean endpoint |
| --- | --- |
| Real-linear surjective Banach isometries act by composition on the actual rational balls and give all structure automorphisms | `ballAutomorphismEquiv`, `ballAutomorphism_mul_apply`, `ballAutomorphismGroupIso`, `ball_mul_apply` |
| A normal-form map is onto exactly when its order and Hilbert factors are onto | `surjective_iff` |
| The prescribed normal form composes componentwise | `assemble_apply`, `automorphismMulEquiv` |
| The groups carry the discrete, pointwise, or strong operator topologies in the statement, and their operations are continuous | `signTopologicalGroup`, `order_tendsto_iff`, `orderTopologicalGroup`, `linear_tendsto_iff`, `linearTopologicalGroup`, `ball_tendsto_iff`, `ballTopologicalGroup` |
| The Hilbert distance between signed row vectors at different indices is `√2`; opposite signs at one index have distance `2` | `signedRow_dist_of_ne`, `signedRow_dist_of_opposite` |
| Pointwise Banach convergence agrees with convergence of the sign, order, and Hilbert factors | `coordinateAxes_dense`, `assemble_tendsto_iff` |
| The decomposition is an isomorphism of topological groups | `automorphismGroupIso` on real-linear Banach isometries and `cor_automorphism_group` on rational-ball structure automorphisms |
| The inverse isomorphism acts by the displayed normal form in every closed rational ball | `cor_automorphism_group_symm_apply` |

## Representations and exact hypotheses

The main endpoint `cor_automorphism_group` has type
`BallAut (OmittedColumn.BanachSum I K) ≃ₜ* Factors I K` in Mathlib.
It takes `I : Type u` with `LinearOrder`, `OrderBot`, `NoMaxOrder`,
`Countable`, and `SuccOrder`, a proof `ModelsNat I`, and `K : Type v`
with `NormedAddCommGroup`, `InnerProductSpace ℝ`, `CompleteSpace`, and
`TopologicalSpace.SeparableSpace`. The levels `u` and `v` are independent. The least element, lack of a maximum, and
successor instances are supplied by the order theory. Zero is allowed
as the Hilbert summand.

`BallAut` uses continuous-logic isomorphisms in the pure rational
Banach-ball language, with the actual closed balls at all nonnegative
rational radii. Its topology is induced by the family of evaluations of
an automorphism on every point of every sort. `ballAutomorphism_tendsto_iff`
checks that this agrees with norm convergence on every vector of the
ambient Banach space. The three factors are the real signs `±1` with the
discrete topology, order isomorphisms `I ≃o I` with pointwise convergence
for the discrete index type, and the real-linear isometric equivalences
`K ≃ₗᵢ[ℝ] K` with the strong operator topology. The group law in the
order and isometry factors is function composition. The new topology
instances are available through `open scoped YTheoryNIP.AutomorphismGroup`.

The onto criterion uses Theorem 3.13 on the inverse of the surjective
Banach isometry. Uniqueness applied to the composite with that inverse
forces the order and Hilbert parts to compose to their identities.
Conversely, inverses of the two factors and the inverse sign give a
right inverse for the normal-form map. This gives the multiplicative
bijection whose assembly map is the inverse of the displayed decomposition.

In the topology proof, an arbitrary filter converging pointwise in the
Banach norm gives convergence after the continuous projection onto the
visible Hilbert coordinates. A ball of radius `1` around a signed row
vector forces agreement of both the sign and the row label by the two
distance calculations. Projecting evaluations at `(0,k)` gives convergence
on the Hilbert summand. In the other direction, eventual agreement at
finitely many labels gives eventual agreement on each finite linear
combination of axes. Density and the uniform isometry bound give pointwise
Hilbert convergence on all visible vectors. Combining this with convergence
on the Hilbert summand and the continuous equivalence to the augmented
Banach norm proves continuity of assembly.

## Package build

Lean and Mathlib retain the v4.29.1 pins. The Mathlib revision is
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. From this package directory,
`lake build` exited 0.

```text
Build completed successfully (8415 jobs).
```

## Axiom audit

`lake env lean scripts/AutomorphismGroupAxiomAudit.lean` exited 0.
The script prints the public signatures, checks the topological group
instances, and audits 36 declarations. Of these, 33 report exactly
`propext`, `Classical.choice`, and `Quot.sound`. The remaining three,
`YTheoryNIP.ElementaryCellMap.orderStructureIso`,
`YTheoryNIP.AutomorphismGroup.orderGroup`, and
`YTheoryNIP.AutomorphismGroup.orderElementary`, report `propext` and
`Quot.sound`. The endpoints have no placeholder dependencies or custom axioms.
