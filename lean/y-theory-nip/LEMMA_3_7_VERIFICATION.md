# Lemma 3.7 and the Step 3 input

This record describes the proof with a supplied order ultrapower
isomorphism. The later
[countable back-and-forth proof](LEMMA_3_7_BACK_AND_FORTH.md)
derives both conclusions of Lemma 3.7 from the order theory and supplies
the Step 3 input.

## Source and remaining obligation

The source is `../arxiv/v1alt/main.tex`. Lemma 3.6
(`lem:ultra-relabel`) begins at line 1186. Lemma 3.7
(`lem:successor-inclusion`) begins at line 1230. The Step 3 application is
at lines 1462–1468. The source SHA-256 for `main.tex` is
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.

The relabeling, comparison of Banach sentence values, and elementarity of
the specified initial-coordinate map are verified with the common
classical order ultrapower supplied. The manuscript supplies that input
by Keisler–Shelah. The pinned libraries provide classical and continuous
Łoś, but the existence of a common order ultrapower isomorphism for the
two given countable models has no verified proof or imported theorem
here. Both conclusions of Lemma 3.7 therefore have an explicit additional
input in the proof recorded here.

Concretely, the remaining input for the manuscript's route, at these
universe levels, is a carrier `Ω : Type`, an ultrafilter
`U : Ultrafilter Ω`, and an isomorphism
`σ : OmittedColumnPower.GermOf U I ≃o OmittedColumnPower.GermOf U J`
for any countable `I, J : Type` satisfying `OrderPresentation.ModelsNat`.
The order language has one binary relation interpreted as strict order.
The same ultrafilter is used for the order germs and the analytic and
rational-ball ultrapowers. The hypothesis is a parameter of the proven
theorems.

## Manuscript correspondence

| Manuscript assertion | Lean endpoints and representation |
| --- | --- |
| Relabeling the closed indexed spans | `CoordinatePowerRelabel.indexed_orthonormal` constructs the orthonormal family on row and omitted-column germs. `spanIso` is the Hilbert-basis reindexing and `spanIso_axis` computes its action. |
| Relabeling the orthogonal complements | A based bijection between the two countably infinite factor orders restricts to a bijection of the omitted-column types. `CoordinatePowerRelabel.complementIso` restricts the induced Hilbert ultrapower isometry to the orthogonal complements. `hilbertRelabel` combines the two maps by orthogonal decomposition. |
| Preservation of (the omitted-column form of) `eq:qultradecomp` | `OrderPowerRelabel.columnGerms` identifies column germs with the order germs above the least point. `hilbertOrderIso_q` matches admissible ordered pairs in both directions and uses inner-product preservation. The bounded-representative formula and its completed norm identity are reused from `OmittedColumnPower.tendsto_qPower` and `AddHilbertSummand.picture_norm_sq`. |
| Surjective isometry of the Banach ultrapowers in Lemma 3.6 | `OrderPowerRelabel.sumPowerIso U K σ` handles the omitted-column model with a common Hilbert summand `K`. Its norm proof uses the completed ultrapower identity for the augmentation. `fullPowerIso` uses `K = ℝ` and the least-column splitting `StepThree.fullIso` for the full model. |
| `Y_I ≡ Y_J` in Lemma 3.7 | `SuccessorInclusion.full_equivalent_modelsNat_of_orderPowerIso U hI hJ σ` gives equality of every sentence value on the actual rational balls `RationalNormBall E R`, indexed by `R : ℚ≥0` with the Banach metric. It derives the least point and absence of a maximum from the order theory. Its proof uses the analytic-to-logical ultrapower comparison and the two elementary diagonals. |
| The concrete space at `I = ℕ` | `SuccessorInclusion.naturalCoordinates` is a surjective real-linear isometry from `StepThree.Full ℕ` to the existing `NormFormula.HalfGraph.Y`. `fullQ_nat` checks the seminorms before passing to the augmented norm. |
| The initial successor chain | `OrderPresentation.succOrderOfModelsNat` constructs the successor from a classical sentence. `OrderPowerRelabel.constIndex_covBy` shows that the constant germs preserve covers. `constIndex_chain` shows that the order isomorphism sends the constant germ at each chain position to the one at the same position. Lean indexes the chain from zero, so index zero is the manuscript's \(c_1\). |
| The specified inclusion on the diagonal copies | `OrderPowerRelabel.fullPowerIso_diagonal_row`, `fullPowerIso_diagonal_col`, and `fullPowerIso_diagonal_bot_col` handle the two axes and the exceptional least column. `SuccessorInclusion.initialIsometry_diagonal` extends this identity to every vector by density of the axes and closedness of the target diagonal. |
| Elementarity of the specified initial inclusion | `SuccessorInclusion.concreteInitial_modelsNat_of_orderPowerIso U hJ σ` is an elementary embedding from `concreteY` to the balls of `StepThree.Full J`, where `σ` is directed from the order ultrapower of ℕ to that of J. Its linear map is verified on the existing `xInY` and `yInY` axes by `concreteInitialLinear_row` and `concreteInitialLinear_col`, and `concreteInitial_val` identifies the coordinate map on each ball. |
| Application to Step 3 | `SuccessorInclusion.stepThree_modelsNat_of_orderPowerIso U hI σ` takes `σ : GermOf U I ≃o GermOf U ℕ`. It supplies `Y_I ≡ Y` to the existing Step 3 theorem and concludes that `OmittedColumn.BanachSum I K` is a model of `theoryY`. The remaining hypotheses on `K : Type` are the real inner-product space instances, completeness, and separability. The order and all analytic carriers here use universe zero. |

## Lemma 3.6 action on arbitrary germs

The prescribed isometries are `YTheoryNIP.OrderPowerRelabel.fullPowerIso`
for the full spaces and `YTheoryNIP.OrderPowerRelabel.sumPowerIso` for the
omitted-column spaces with a fixed Hilbert summand `K`. The omitted-column
case of the lemma uses `K := StepThree.ZeroHilbert`. The existing
`StepThree.baseEquiv` drops this zero summand, preserving the remaining
coordinate. Both maps are surjective real-linear isometries of the
completed analytic Banach ultrapowers. They take `Ω : Type u`,
`I : Type v`, and `J : Type w`, with independent universe levels,
the same supplied `U : Ultrafilter Ω`, and the order isomorphism
`σ : GermOf U I ≃o GermOf U J`. The linear orders `I` and `J` are
countable, have a least point, and have no greatest point. These
instances suffice for the relabeling and are available for the
manuscript's countable models of `Th(ℕ,<)`. The sum version uses
`K : Type x` in an independent universe, with the real inner-product
space instances. There is no smallness or countability assumption on
the ultrafilter index carrier `Ω`.

The comparison `AddHilbertSummand.picture_norm_sq` and the full-space
splitting `StepThree.fullIso` are also universe-polymorphic. The
rational-ball consequence `fullEquiv_of_orderPowerIso` uses the
diagonal maps for that same ultrafilter and gives equality of all
sentence values.

| Prescribed action | Public declaration in `YTheoryNIP.OrderPowerRelabel` |
| --- | --- |
| Omitted-column row indexed by any order germ `a` goes to the row at `σ a`. | `sumPowerIso_row` |
| Omitted-column column indexed by any germ `b` of columns above the least point goes to the column at `relabelColumns U σ b`. The underlying germ is the image under `σ`. | `sumPowerIso_column`, `relabelColumns_val` |
| Full row indexed by any order germ `a` goes to the row at `σ a`. | `fullPowerIso_row` |
| Full column indexed by any order germ `b` goes to the column at `σ b`, also when `b` is least. | `fullPowerIso_column` |

The four representative checks `sumRow_rep`, `sumColumn_rep`,
`fullRow_rep`, and `fullColumn_rep` give the actual `ofBounded` classes
of the pointwise Banach axes for any representative. The norm bound 3
suffices for all four families. The omitted-column action uses the
Hilbert presentation of these classes. For the full space, the pointwise
splitting gives the same action above the least column. The least germ is
represented by the constant least index, and its vector is fixed under
the identification of the two least-column summands. The two ultrapower
constructions use the same `U`.

The [combined build and audit](MANUSCRIPT_VERIFICATION.md#build-and-axiom-audit)
prints the signatures of both isometries, all four action theorems
and all four representative checks. The current `lake build` passed
all 8473 jobs. The 54-declaration `Lemma37AxiomAudit.lean` also passed.
Both isometries and all four action theorems report
`[propext, Classical.choice, Quot.sound]`. All ten `v1alt` SHA-256
hashes matched the pre-work snapshot.

## Source hashes

`v1alt` was read-only. These SHA-256 values were identical at the start
and after verification.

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

The pins are Lean and Mathlib `v4.29.1`, with Mathlib at
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`.

| Command | Exit | Result |
| --- | ---: | --- |
| `lake build` | 0 | `Build completed successfully (8344 jobs).` |
| `lake env lean scripts/Lemma37AxiomAudit.lean` | 0 | 54 declarations audited and 10 exact signatures printed. In particular, the two conditional Lemma 3.7 endpoints and the conditional Step 3 endpoint depend on `[propext, Classical.choice, Quot.sound]`. That is the dependency list for 52 declarations. The other two depend on `[propext, Quot.sound]`. |
| `lake env lean scripts/StepThreeAxiomAudit.lean` | 0 | Regression audit after generalizing the Hilbert presentation to the common ultrafilter carrier. 92 declarations depend on `[propext, Classical.choice, Quot.sound]` and two depend on `[propext, Quot.sound]`. |

The final build and audit produced no warnings. The package source scan
found no `sorry`, `admit`, `axiom`, or `sorryAx` declarations or tokens.
