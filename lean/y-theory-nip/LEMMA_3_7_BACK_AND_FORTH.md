# Lemma 3.7 by countable back-and-forth

The [manuscript audit](MANUSCRIPT_VERIFICATION.md#banach-coordinate-maps-on-the-original-carriers)
records the carrier-universe update and the corresponding build and axiom audit.


The source is `../arxiv/v1alt/main.tex`, Lemma 3.7
(`lem:successor-inclusion`, lines 1230–1261), and the application in Step 3 of
`thm:separable-classification`. This proof uses one nonprincipal
ultrafilter on ℕ internally. Its two order ultrapowers enter through
finite tuples of the same complete order type. The previous
[relabeling record](LEMMA_3_7_VERIFICATION.md) describes the separate
argument with a supplied global order isomorphism.

## Proof correspondence

| Assertion | Lean endpoint |
| --- | --- |
| A finitely satisfiable sequence of order formulas over a finite tuple has a realization | `OrderPowerTypes.realizes_sequence` uses classical Łoś and, at coordinate `n`, chooses a witness for the longest satisfiable initial segment of length at most `n`. The ultrafilter refines `atTop`. |
| The same-type relation extends by a new label on either side | `OrderPowerTypes.SameType.extend` enumerates the countable collection of formulas, includes each formula or its negation according to the source tuple, and uses the preceding realization theorem. `CoordinatePositions.Position.extendLeft` and `extendRight` extend the finite match. The auxiliary bijection of germs fixes the least point and agrees with the old bijection on the old tuple. |
| The Hilbert and Banach norms agree on a finite position | `FinitePowerCoordinates.transport_q` extends the matched tuple by the two labels of an arbitrary admissible pair. On matched labels, the corresponding coefficients agree by Hilbert reindexing. Coefficients outside the supported labels vanish, including those of every vector in the orthogonal complement. The same argument in the other direction gives equality of the two suprema. `PowerBackAndForth.relabel_norm` uses the completed ultrapower norm identity from Lemma 3.8. |
| Both sides have dense sets of available quantifier witnesses | `FinitePowerCoordinates.algebraic_dense` and `exists_finite_support` handle the algebraic span of the indexed axes together with the entire invisible complement. `PowerBackAndForth.positions_forth` and `positions_back` extend the position to include the support of an algebraic witness. The density theorem for closed rational balls keeps witnesses in the required sort, including radius zero. |
| Corresponding assignments give equal continuous formula values | `Alignment.realizes_eq` uses the rational-ball structure embeddings on each partial position for atomic formulas. The two dense extension properties and continuity give the induction for infima and suprema. |
| The full models satisfy the same sentences | `Lemma37.full_elementarilyEquivalent_modelsNat` derives the needed order instances from `OrderPresentation.ModelsNat`. It uses the least-column splitting and the elementary diagonals from the analytic-to-logical ultrapower comparison. |
| The inclusion along the initial successor chain is elementary | `InitialCoordinateEmbedding.exists_chain_position` matches each finite prefix by preservation of the least point and covers. `linearMap_axis` checks the specified map on both coordinate axes. The finite-position norm calculation gives `linearMap_norm` by density. The diagonal comparisons for finite-support parameter tuples and continuity give `isElementary`. `concreteElementary_modelsNat` uses the natural-coordinate isometry to give the embedding from the existing concrete `Y`. |
| Step 3 | `Lemma37.stepThree_modelsNat` derives `Y_I ≡ Y` from Lemma 3.7 and applies the previous Step 3 theorem to `OmittedColumn.BanachSum I K`. |

The order universes are independent, and the initial-chain map has arbitrary target universe. The order hypotheses are a countable
linear order and `OrderPresentation.ModelsNat I`, meaning a model of
the complete classical theory of `(ℕ,<)`. The classical order language
has one binary relation interpreted as strict order. The Banach language
is `IntrinsicFormula.language`, with actual closed rational ball sorts
`RationalNormBall E R` for `R : ℚ≥0` and the Banach metric on each ball.
The Step 3 theorem also takes a complete separable real inner-product
space `K`. The initial inclusion uses zero-based chain indexing, where
Lean index zero is the manuscript's first point. The underlying map is defined directly by coordinate inclusion. The ultrafilter is chosen in the proofs of norm and formula preservation.


## Source snapshot

The verification read the v1alt directory without writing to it. The
following SHA-256 values were the same at the beginning and at the end.

| File | SHA-256 |
| --- | --- |
| `bibliography.bib` | `d591714de52f67525e54704079176a3c0bbe8c709106af01f8682c863c659b92` |
| `main.aux` | `0ca7045faafdc31b52ec59c344d0550497525d658963e846266115770ae36aad` |
| `main.bbl` | `2d631af00b5ac29a5759891ce6289b01f2c32f74ddf51cfc3f38e403e7859f37` |
| `main.blg` | `95c696276a0ade1b9b98cbd76a94ec890807686ce89e6a237323bb065a30ae69` |
| `main.log` | `ac239682c6037abe3d35a047d66399074785aaf8c65edf96ac77b6d746dfeca9` |
| `main.out` | `e122ab7ddf19a5633d457e730fcf9f1f25c23658a2a7dd848113953952fded03` |
| `main.pdf` | `4cdf8296a146612026b60313ae60481bd67bb63db9e1868ca0f5e3fad03c3712` |
| `main.synctex.gz` | `032222bb385ce5299097fae37a37263235620a592c47b898d1b09b35b553b4d4` |
| `main.tex` | `0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297` |
| `strong_separability.tex` | `92028bd46e1c4d681fcdd27eece6a6afa3a0f7d1a8023b5eb3489dd246100924` |

## Build and audit

The verification used the existing Lean and Mathlib `v4.29.1` pins,
with Mathlib at `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.

| Command | Exit | Result |
| --- | ---: | --- |
| `lake build` | 0 | `Build completed successfully (8351 jobs).` |
| `lake env lean scripts/Lemma37BackAndForthAxiomAudit.lean` | 0 | 49 declarations audited and 10 exact signatures printed. 47 declarations, including both Lemma 3.7 endpoints and the Step 3 theorem, depend on `[propext, Classical.choice, Quot.sound]`. The other two depend on `[propext, Quot.sound]`. |

The final build and audit produced no warnings. The downstream Lean
source scan found zero matches for `sorry`, `admit`, `axiom`, or `sorryAx`.
