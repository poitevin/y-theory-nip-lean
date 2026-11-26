# Auxiliary Banach-ball interpretation and the orbit calculation

The manuscript statements are `lem:interp` and `lem:orbit` in
`../arxiv/v1alt/main.tex`, beginning at lines 212 and 367.
The SHA-256 of `main.tex` is
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.

## Uniform interpretation of Banach balls

The auxiliary signature is `YTheoryNIP.AuxiliaryLanguage.language`.
A sort `some R`, for `R : ℚ≥0`, is the Hilbert ball of radius `R`.
The sort `none` is the index order and has the zero-one metric.
The Hilbert operations are the library's rational-ball operations.
The two additional function symbols send an index to its row or
column vector in the Hilbert unit ball. The rigid order predicate
takes the numeric value one for a true comparison. The formal
signature uses Hilbert distance and rational operations, with
polarization in the ordered-pair formula for the inner-product
calculation.

The complete auxiliary theory is the theory of the standard
presentation with natural-number indices and the two coordinate
axes. The abstract model endpoints accept that theory and
completeness of each Hilbert ball. Separation of the auxiliary
structure supplies separation of the interpreted structure. The
formulas and completed product results are universe-polymorphic.
The elementary-map endpoint takes
`P : CompletePresentation.{u}` and `Q : CompletePresentation.{v}`
with independent carrier universes. Given
`f : ElementaryEmbedding P.aux Q.aux`, it returns an elementary
embedding of type `ElementaryEmbedding P.Banach Q.Banach` in the
rational Banach-ball language. A complete presentation consists of a
model of the auxiliary theory and completeness of each of its rational
Hilbert balls. For `R : ℚ≥0` and `x : ModelBall P.aux R`, the pointwise
statement is `(modelInterpretedElementary f R x).val = f (some R) x.val`.

The following names are relative to `YTheoryNIP.AuxiliaryLanguage`,
except for the radial results in `YTheoryNIP.BanachBallRadial`.

| Manuscript assertion | Lean endpoint |
| --- | --- |
| The ordered-pair supremum and the augmented norm are parameter-free formulas | `qFormula_eval`, `normFormula_eval` on standard Hilbert presentations |
| The concrete seminorm and interpreted Banach space agree with the existing Y | `q_concrete`, `concreteIso` |
| The radial map moves by the norm excess in the augmented metric and by at most that excess in the Hilbert metric | `BanachBallRadial.norm_project_le`, `augmentedNorm_sub_project`, `dist_project_le` |
| The one-sided witness estimate holds in every model | `exists_approximate_radial_witness` transfers a sentence and `exists_radial_witness` uses completeness to obtain an exact zero |
| The penalty converges uniformly to the restricted infimum | `restrictedInf_error_model`, `restrictedInf_uniform_model`, using the formula modulus at `1/k` |
| The interpreted set is uniformly definable by distance | `ballDistance_uniform` approximates the actual Hilbert set distance divided by the Hilbert sort's metric bound |
| The carrier is the norm-excess zero set with the augmented metric and restricted rational operations | `augmentedDist_comparison`, `modelBallFunction`, `operation_dist_bound`, `modelBanachPrestructure`, `modelBanachStructure`, `modelBallMetric_complete` |
| Every Banach formula has uniform auxiliary approximants on the interpreted sorts, including both restricted quantifiers | `modelTerm_eval`, `modelDistanceFormula_eval`, `modelFormula_approximation` |
| The induced map of Banach balls is elementary | `modelInterpretedElementary` uses `mapModelBanach_formula` for formula preservation. `modelInterpretedElementary_apply_val` identifies its action with the given auxiliary map restricted to each original zero-set ball. |
| The interpretation commutes with completed ultraproducts | `interpretedUltraproductIso`, with the canonical representative identity in `interpretedUltraproductIso_apply_rep` |

For the elementary-map comparison, the proof first restricts the
given map to the original zero sets, including the radius-zero sort.
The translation of the distance atom preserves the interpreted metric,
and the auxiliary map preserves the restricted operations. Lifting
the two auxiliary carriers to the common maximum universe yields
sortwise isomorphisms. Their restrictions are isomorphisms of the
interpreted Banach balls, with surjectivity supplied by the inverse
auxiliary maps. A single auxiliary approximant works on both lifted
presentations. Its values agree by elementarity of the original map,
and the isomorphisms transport the Banach formula values back to the
original assignments.

For the product comparison, factor zero-set representatives map to
zero-set points by Łoś. Any point in the completed auxiliary zero set
is approximated by auxiliary representatives. Small excess and the
radial witness estimate replace each representative coordinate by a
factorwise zero. The two metric comparisons give density in the
augmented metric as well. On representatives, the augmented distance
is the ultralimit of the factor augmented distances. The comparison
preserves the rational operations on representatives and extends
isometrically to the completed products.

## Orbit lemma

`finite_large_axis_coefficients` proves the finite Bessel bound in
the form needed for the diagonal argument. The endpoint
`eventually_constant_of_nonzero_axis_limit` proves that a nonzero
ultralimit coefficient against a fixed vector comes from one fixed
index on an ultrafilter-large set. These statements allow an
uncountable set of axes.

`exists_hilbert_relabel` takes a standard presentation with a complete
Hilbert carrier, an orthonormal row-and-column family, a supplied global
order automorphism, the coefficient matches along it, and equality
of full Gram matrices. It builds the Hilbert relabeling by reindexing
the closed span and using `exists_linearIsometryEquiv_of_gram_eq` on
its orthogonal complement. `structureIso` checks the actual auxiliary
structure isomorphism. `formula_eq_of_global_relabel` gives equality
of all auxiliary formula values on the specified rational Hilbert
balls under the supplied relabeling.

### The auxiliary ultrapower and diagonal support

The declarations below are in `YTheoryNIP.AuxiliaryLanguage`, in
`YTheoryNIP/AuxiliaryAxisPower.lean`. The input is a standard
presentation `standard A`, where `A : Axes I H`, `I` is a nonempty
linear order, and `H` is a real inner-product space. The ultrapower
comparison works for any ultrafilter `U : Ultrafilter Ω`, including
principal ones. The definition of the analytic ultrapower includes
metric completion and these statements require no completeness
assumption on the original `H`.

| Manuscript step | Public Lean endpoint and scope |
| --- | --- |
| Form the auxiliary ultrapower over the same ultrafilter as the order ultrapower | `powerAxes`, `axisPowerIso`. An isomorphism from the completed logical ultrapower of `standard A` to `standard (powerAxes U A)`, with order sort `GermOf U I` and each Hilbert sort the closed rational ball in `BanachUltrapower U H`. |
| Identify evaluations on representatives | `axisPowerIso_index_rep` sends an order representative to its germ. `axisPowerIso_ball_rep` sends a family of radius-`r` ball representatives to the analytic class of that same bounded family. |
| The auxiliary diagonal is elementary | `axisDiagonalElementary`, `axisDiagonalElementary_index`, `axisDiagonalElementary_ball`. The underlying sort maps are the constant index germ `diagonalIndex` and the analytic diagonal isometry restricted to each rational Hilbert ball. |
| Diagonal vectors have exactly their original indexed coefficients | `powerAxes_orthonormal` preserves joint orthonormality. `power_coefficient_diagonal` preserves coefficients at diagonal axes. `exists_diagonal_of_nonzero_power_coefficient` shows any nonzero coefficient comes from such an axis. `indexSupport_diagonal` identifies the union of both supports over the tuple with the image under `diagonalIndex`. `indexSupport_countable` shows this union is countable even for an uncountable order. |
| Auxiliary formula values agree after extending the support bijection in the power | `formula_eq_of_power_relabel` gives equality for each auxiliary formula on the chosen rational Hilbert balls. |
| Formula values agree on the interpreted Banach balls | `banach_formula_eq_of_power_relabel` gives equality for each pure rational Banach-ball formula using uniform auxiliary approximation. |

For the completed comparison, the representative map preserves the
discrete order metric and the primitive order predicate by eventual
equality and comparison. It uses the analytic rational-ball comparison
for the Hilbert sorts and sends each row or column symbol to the analytic
class of the corresponding family of vectors. It is surjective on index
germs and has dense range in the Hilbert balls. The index metric is
complete because every Cauchy sequence stabilizes. The isometric
comparison extends to a sortwise surjective isomorphism of the
completions, using `completionIsoComplete` for the analytic target.

The earlier conditional formula endpoints take a jointly orthonormal axis family, a finite
tuple on each side with common rational radii, a bijection `f` of their
index supports, equality of row and column coefficients along `f` and
equality of their full Hilbert Gram matrices. They also take an order
automorphism `σ : GermOf U I ≃o GermOf U I` with
`σ (diagonalIndex U i.val) = diagonalIndex U (f i).val` for each support
index `i`. Off-support coefficients vanish. The Banach endpoint uses
the augmented ball sorts of `banachStructure A` and reads their
underlying vectors in `H`.

### Countable back-and-forth from the partial elementary map

`OrderPowerTypes.Matches` expresses partial elementarity of a relation:
every finite tuple selected from it has the same complete first-order
type in the pure strict-order language. `supportGraph f` is the graph of
the manuscript's bijection of supported indices. `SupportMatch A a b f`
requires `Matches (supportGraph f)`, equality of both coefficients at
each matched pair for every tuple component, and equality of the full
Hilbert Gram matrices. Empty supports and repeated indices in a test
tuple are allowed.

The proof uses a single auxiliary ultrapower over a nonprincipal
ultrafilter on ℕ. `Matches.diagonal` transfers the original match to the
order power. `realizes_sequence_varying` realizes a countable,
finitely satisfiable list whose finite parameter tuple may vary with
each constraint. `Matches.extend_one` applies this to the complete
order type of a new point over a countable match.
`Matches.extend_countable` iterates over a countable set and takes the
union. The inverse relation gives the same extension for the range.

The indexed support of any individual Hilbert witness is countable.
An index witness uses just one label. Each extension therefore
includes the entire support of the selected witness and keeps all old
matches. `germ_uncountable` implies that a countable match of labels
extends to a permutation of the underlying set of indices.
`exists_hilbert_permutation` realizes that permutation on the Hilbert
axes and uses the Gram matrix on the orthogonal complement. Its
construction after an extension still sends all the old Hilbert
parameters to their prescribed partners. Every index term denotes
one of the named variables because no function symbol takes values in
the index sort. The order predicate thus only tests labels on the
partial elementary match. The rational operations, the coordinate
maps, and the normalized metrics are preserved by the Hilbert
isometry and the permutation. These atomic checks and the exact
forth and back witnesses prove preservation of both quantifiers.
Łoś descends the formula equality to the original model. This
replaces the manuscript's use of Keisler–Shelah for the orbit lemma.

| Manuscript conclusion | Public Lean endpoint |
| --- | --- |
| Formula agreement in the auxiliary power | `AuxiliaryLanguage.formula_eq_of_countable_match_in_power`. The index sort is the ultrapower of an infinite nonempty linear order, the Hilbert carrier is complete, and the countable relation covers both supports. |
| Auxiliary agreement on a standard presentation | `AuxiliaryLanguage.formula_eq_of_partial_elementary_match`. An infinite nonempty linear order and jointly orthonormal axes suffice. The support data are `SupportMatch`. |
| Banach agreement on a standard presentation | `AuxiliaryLanguage.banach_formula_eq_of_partial_elementary_match`, on the actual augmented rational ball sorts, by the uniform auxiliary approximants. |
| Standard carriers for an arbitrary auxiliary model | `AuxiliaryLanguage.exists_standard_hilbert_order` gives an isomorphism of the mixed rational-ball language for a separated model of `AuxiliaryLanguage.theory` in any carrier universe, with complete rational Hilbert balls. |
| Auxiliary type in the manuscript's elementary extension | `AuxiliaryLanguage.orbitLemma_auxiliary` for a separated model of that theory in any carrier universe, with complete rational Hilbert balls and a finite tuple on specified rational Hilbert balls on each side. |
| Banach type in the same extension | `AuxiliaryLanguage.orbitLemma_banach` on the actual interpreted Banach-ball structure of that model, with the chosen common rational radii. |

The reconstruction first embeds the auxiliary model elementarily
in a power of the concrete auxiliary structure.
`axisPowerIso` identifies the ambient carriers. For an image vector
lying within a smaller rational radius, an existential distance
formula gives arbitrarily accurate approximants from that source
radius. Completeness of the source ball makes its isometric image
closed, so the image contains the vector at that radius. This proves
that the union of the image balls is closed and stable under real
scalar multiplication, using rational scalars and closure. Its
closed Hilbert subspace has exactly the required rational balls. The
index sort keeps the original set, with the order pulled back from
the ambient embedding. The named axes are the images of the model's
actual row and column functions. The Lean isomorphism verifies the
metric and every primitive symbol. The order is infinite by transfer
of the existence of a greater index.

`orbitCoordinates` supplies these coordinates from the theory and
completeness hypotheses. The two `orbitLemma_*` endpoints use that
construction directly. The variants
`model_formula_eq_of_partial_elementary_match` and
`model_banach_formula_eq_of_partial_elementary_match` also work with
any supplied isomorphic Hilbert-and-order presentation. The manuscript
states an elementary extension of the concrete auxiliary model.
The Lean endpoints use its complete auxiliary theory, which suffices
for the argument. Both endpoints take
`M : ContinuousLogic.Structure.{0, 0, 0, u} AuxiliaryLanguage.language`
for arbitrary `u`, and assume completeness of each Hilbert sort
`M.Carrier (some R)`. The reconstructed order and Hilbert space live
in that same carrier universe. A finite Hilbert tuple may use any
common rational radius for each corresponding component.

The local `ElementaryUltrapower.exists_elementaryEmbedding` accepts
two independent carrier universes for a fixed language with Type 0
symbols and sorts. The finite diagram proof uses the logic library's
carrier isomorphisms to compare formula values in the common maximum
universe. It then transports the approximate namings back to the
original target. The resulting ultrafilter is on the type of namings
from the original source to the original target. In the reconstruction
this target is the original concrete auxiliary model. The saturation
and countable back-and-forth on the order ultrapower also work in the
arbitrary carrier universe `u`.

## Reusable local libraries

- `lean/cl_lean_library` supplies the typed syntax, Łoś, exact metric
  completions, formula moduli, and the comparison of models by sentence
  values. For related saturation arguments,
  `Elementary/SaturatedEmbedding.lean` supplies
  `CarrierSubsetPartialMap.exists_insert_one`,
  `Elementary/ParameterExtension.lean` supplies
  `IsSaturated.exists_parameterExtension`, and
  `Elementary/StrongHomogeneity.lean` supplies
  `CarrierSubsetPartialMap.exists_automorphism_of_parameterSameType`.
  The last result assumes saturation and the stated carrier-cardinality
  bound. The workspace scan found no theorem supplying a common order
  ultrapower isomorphism over the named supports.
- `settled/norm_formula/lean` supplies the concrete half-graph norms,
  the augmented seminorm and renorming, and models for rational-ball
  ultrapower comparisons. Its `XHilbertBallDirectedUnion.lean`
  reconstructs an auxiliary Hilbert carrier for a different theory and
  gives a template for a carrier reconstruction here.
- The Gurarij Lean package
  has a radial-envelope construction for its
  Banach-lattice model theory. This milestone uses the existing
  downstream dependencies.

## Build and axiom audit

- `lake build` exited 0 with `Build completed successfully (8473 jobs).`
  The Lean and Mathlib pins stay at v4.29.1.
- `lake env lean scripts/AuxiliaryInterpretationAxiomAudit.lean` exited 0.
  It prints 48 signatures and audits 106 declarations.
  Of these, 101 depend on `[propext, Classical.choice, Quot.sound]`.
  `diagonalIndex`, `SameType.reindex`, `Matches`, and `Matches.swap`
  depend on `[propext, Quot.sound]`. `supportGraph` depends on
  `[Quot.sound]`.
  No custom axioms or placeholder dependencies were reported.
- All ten `v1alt` SHA-256 entries match their pre-work values, including
  the contents reached through the bibliography symlink.
