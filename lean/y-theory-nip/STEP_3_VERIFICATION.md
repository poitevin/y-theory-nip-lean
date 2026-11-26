# Lemma 3.8 and Theorem 3.9, Step 3

The [manuscript audit](MANUSCRIPT_VERIFICATION.md#banach-coordinate-maps-on-the-original-carriers)
records the carrier-universe update and the corresponding build and axiom audit.



The subsequent [Lemma 3.7 proof by countable back-and-forth](LEMMA_3_7_BACK_AND_FORTH.md)
supplies the equivalence used in Step 3. Its unconditional endpoint on
a countable model of the order theory is `Lemma37.stepThree_modelsNat`.

## Source and statement

The source is `../arxiv/v1alt/main.tex`, lines 1263–1303
(`lem:add-hilbert-summand`) and 1462–1468 (`thm:separable-classification`).
The toolchain is Lean and Mathlib `v4.29.1`, with Mathlib at
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`.

`AddHilbertSummand.canonical` is the real-linear isometry sending
`(z,k)` to `(z,(k,0))`. Its source and target are `OmittedColumn.BanachSum I K`
and `OmittedColumn.BanachSum I (WithLp 2 (K × K₁))`. The coordinate space is
`WithLp 2 (lp (fun _ : I => ℝ) 2 × lp (fun _ : Columns I => ℝ) 2)`,
where `Columns I = {j : I // ⊥ < j}`. The Step 2 and Step 3 constructions
use the same pair-coordinate seminorm and `NormFormula.AugmentedSpace`.
The norm square is the Hilbert norm square plus the seminorm square.
The elementary embedding is in `IntrinsicFormula.language`, the pure
rational Banach-ball language, with actual closed balls
`RationalNormBall E R` indexed by `R : ℚ≥0`. Each ball has the original
Banach metric.

`AddHilbertSummand.addHilbertSummand` works with a countable linear order
with a least point and no largest point. `StepThree.addHilbertSummand_modelsNat`
deduces the necessary order instances from `OrderPresentation.ModelsNat I`,
which is satisfaction of the complete classical theory of `(ℕ,<)` in a
language with one binary relation, interpreted as strict order. The
carriers of the order and both Hilbert summands have independent universe levels.
The new summand is a complete separable real inner-product space. The
initial summand only needs the real inner-product space instances for
Lemma 3.8, so in particular it can be any separable real Hilbert space.
Both summands can be zero. Lemma 3.8 has no input from Lemma 3.7 and no
input asserting an elementary embedding into an ultrapower.

## 1. Hilbert ultrapower and seminorm

| Manuscript assertion | Lean endpoint |
| --- | --- |
| Indexed rows and indexed columns strictly above the least index of the ultrapower | `OmittedColumnPower.indexedRow`, `indexedCol`, `column_indices`. The indices are germs for the same ultrafilter as the Hilbert ultrapower. |
| Closed coordinate span and its orthogonal complement | `OmittedColumnPower.A`, `D`, `isClosed_A`, `mem_D_iff`. |
| The diagonal coordinate space lies in the closed span | `OmittedColumnPower.diagonal_mem_A` extends the result on the axes using the density theorem `HilbertCoordinates.span_coordinates`. |
| Ultralimit of the coordinate seminorm, equation `eq:qultradecomp` with the least column omitted | `OmittedColumnPower.pair_indices` identifies the ordered pairs and `tendsto_qPower` proves the supremum formula on bounded representatives. `qPower_continuous` and `AddHilbertSummand.picture_norm_sq` make the resulting norm calculation valid on the completed space. |
| The seminorm depends only on the projection onto the span | `OmittedColumnPower.qPower_add_D` and `qPower_projection`. |
| The finite Hilbert sums commute with ultrapowers | `UltrapowerMaps.splitIso` is the surjective Hilbert isometry induced by coordinate projections, with `splitIso_diagonal` computing its values. `AddHilbertSummand.picture` and `targetPicture` combine these identifications with the renorming maps. |

## 2. Block averages and absorption

`HilbertBlocks.blockIndex` divides the given enumeration into disjoint
blocks of size `n` for positive `n`. `block_orthonormal` and
`blockIsometry_unit` verify the normalized block vectors and the action
on the unit basis. `blockIsometry_row_bound` proves the bound
`C / √n` for each row with no restriction on which row is chosen.
`blockIsometry_inner_col` proves that all column coefficients are zero.
`UltrapowerBlocks.blockPower` uses blocks of size `n+1` at the
zero-based index `n`. `blockPower_mem_D` takes the ultralimit for every
varying row index, then uses density and closedness to extend the result
to the complete analytic ultrapower. `intoD` is the resulting Hilbert
isometric embedding. `exists_nonprincipal` supplies an ultrafilter
refining `atTop` on ℕ.

`HilbertCoordinates.separableIsometry` embeds the separable summand itself
into real ℓ₂ on ℕ. The induced ultrapower isometry composed with `intoD`
embeds the ultrapower of the new summand into D.
`HilbertCoordinates.exists_absorption` extends an orthonormal basis for
the embedded Hilbert space to a basis of D. D has infinite basis
cardinality because it also contains a copy of ℓ₂. The cardinal sum
with the basis cardinal of the new summand is therefore equal to the
basis cardinal of D after lifting both cardinalities to a common universe. `AddHilbertSummand.invisible_absorption` gives the
surjective Hilbert isometry from D to the Hilbert sum of D and the
ultrapower of the new summand.

## 3. Canonical inclusion

`AddHilbertSummand.absorbPicture_apply` describes the action of the
ultrapower equivalence in Hilbert coordinates, including the identities
on A and the ultrapower of K. `absorbPicture_q` proves preservation of
the seminorm. `picture_norm_sq` and `targetPicture_norm_sq` give
preservation of the augmented Banach norm by `ultrapowerIsometry`.
`ultrapowerIsometry_diagonal` states the exact commuting identity on
each diagonal vector.

`BanachBallPower.ballPowerIso` compares the completed logical ultrapower
on every rational ball with the actual rational balls of the completed
analytic ultrapower. `diagonalElementary` applies Łoś and
`diagonalElementary_val` checks the analytic representative. These maps
and the commuting identity give `canonical_isElementary_of_absorption`,
and the nonprincipal ultrafilter and block construction discharge its
absorption hypothesis in `addHilbertSummand`.

## 4. Step 3

`StepThree.baseElementary` specializes Lemma 3.8 at the zero Hilbert
space. `baseElementary_val` checks the map on every rational ball.
`StepThree.fullIso` identifies the additional real coordinate with the
least column in the full coordinate model. `fullElementary` is the
second inclusion in Step 3. `fullElementary_row`, `fullElementary_least`, and
`fullElementary_column` specify the row and column values of the inclusion.

`StepThree.stepThree` concludes
`Theory.Models theoryY (BanachBallPower.banachPre (BanachSum I K))`
for a countable linear order with a least point and no largest point,
a complete separable real inner-product space K, and the explicit input
`h37 : ElementarilyEquivalent (BanachBallPower.banachPre (Full I)) concreteY`.
`StepThree.stepThree_modelsNat` derives the order presentation from
`OrderPresentation.ModelsNat I`. The full coordinate model uses two ℓ₂
spaces indexed by I, and the least column does not occur in any admissible
pair. `Lemma37.stepThree_modelsNat` supplies `h37` from the countable
back-and-forth for Lemma 3.7.

## Source hashes

The verification work kept `v1alt` read-only. Four files changed in the
workspace during the run. The text of Lemma 3.8 and Step 3 was compared
against the tool output captured at the beginning and matched exactly.

| File | Initial SHA-256 | Final SHA-256 |
| --- | --- | --- |
| `bibliography.bib` | `d591714de52f67525e54704079176a3c0bbe8c709106af01f8682c863c659b92` | `d591714de52f67525e54704079176a3c0bbe8c709106af01f8682c863c659b92` |
| `main.aux` | `0ca7045faafdc31b52ec59c344d0550497525d658963e846266115770ae36aad` | `0ca7045faafdc31b52ec59c344d0550497525d658963e846266115770ae36aad` |
| `main.bbl` | `2d631af00b5ac29a5759891ce6289b01f2c32f74ddf51cfc3f38e403e7859f37` | `2d631af00b5ac29a5759891ce6289b01f2c32f74ddf51cfc3f38e403e7859f37` |
| `main.blg` | `95c696276a0ade1b9b98cbd76a94ec890807686ce89e6a237323bb065a30ae69` | `95c696276a0ade1b9b98cbd76a94ec890807686ce89e6a237323bb065a30ae69` |
| `main.log` | `86610947d0bf761ab96492189a006857c412a3e95364673da987fa54b577a6bf` | `ac239682c6037abe3d35a047d66399074785aaf8c65edf96ac77b6d746dfeca9` |
| `main.out` | `e122ab7ddf19a5633d457e730fcf9f1f25c23658a2a7dd848113953952fded03` | `e122ab7ddf19a5633d457e730fcf9f1f25c23658a2a7dd848113953952fded03` |
| `main.pdf` | `6322dee37b963c82b1ceaea60fcafd79fb387cb10f3534b1802d12d127d5f0e7` | `4cdf8296a146612026b60313ae60481bd67bb63db9e1868ca0f5e3fad03c3712` |
| `main.synctex.gz` | `1690a716d84a7a926dc4c1ad459304175cd5399cf5ba8a865d540080836d99c3` | `032222bb385ce5299097fae37a37263235620a592c47b898d1b09b35b553b4d4` |
| `main.tex` | `5404b0d4b69eb9c573478cc48320cdd301d35add1c0cb12f1a787275422905f0` | `0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297` |
| `strong_separability.tex` | `92028bd46e1c4d681fcdd27eece6a6afa3a0f7d1a8023b5eb3489dd246100924` | `92028bd46e1c4d681fcdd27eece6a6afa3a0f7d1a8023b5eb3489dd246100924` |

## Build and audit

| Command | Exit | Result |
| --- | ---: | --- |
| `lake build` | 0 | `Build completed successfully (8341 jobs).` |
| `lake env lean scripts/StepThreeAxiomAudit.lean` | 0 | 94 declarations audited and 30 exact signatures printed. 92 declarations, including both Lemma 3.8 and Step 3 endpoints, depend on `[propext, Classical.choice, Quot.sound]`. The other two depend on `[propext, Quot.sound]`. |
| `lake env lean scripts/StepTwoAxiomAudit.lean` | 0 | The rerun after the shared-infrastructure refactor matched the previous Step 2 audit output byte for byte. All 60 declarations depend on `[propext, Classical.choice, Quot.sound]`. |

The final build and both audits produced no warnings. The package's
Lean source scan for `sorry`, `admit`, `axiom`, and `sorryAx` returned zero
matches. The exact statements printed by the audit include the universe
levels, the premisses for the orthogonal-complement isometry, and the
explicit elementary equivalence used in Step 3.
