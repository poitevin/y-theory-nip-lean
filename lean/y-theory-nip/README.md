# Separable models of an NIP Banach space theory in Lean

The [manuscript verification checklist](MANUSCRIPT_VERIFICATION.md) maps
all 31 labeled statements in the current TeX draft to their public Lean
endpoints, scope, and audit.

## November 21 graph audit

The original audit of Lemma 3.3 used the November 21 snapshot of `arxiv/v1alt/main.tex`.
The maintained manuscript is now
in the paper directory. The audited source's SHA-256 is
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.
Lemma 3.3 (`lem:graph-indices`) and its proof are on lines 1006–1069, and the table is on lines 1071–1085.
The downstream uses are Theorem 3.4 (`thm:order-interpretation`, starting at line 1087) and Step 1 of
Theorem 3.9 (`thm:separable-classification`, lines 1323–1428). All entries in `arxiv/v1alt` had
identical SHA-256 digests before and after verification.

## Statement and scope

The Lean assumptions are `[LinearOrder I] [OrderBot I] [SuccOrder I] [NoMaxOrder I]`.
Here `⊥` is the paper's least point `c`, and `Order.succ` is `s`.
In a `SuccOrder` with `NoMaxOrder`, `Order.lt_succ` and `Order.succ_le_of_lt` say that
`succ i` is the least index strictly above `i`. Conversely, the paper's strict successor
at every point supplies `NoMaxOrder` and the `SuccOrder` fields. These are
equivalent presentations of the manuscript's assumptions. In the final uniqueness argument,
`Order.succ_strictMono.injective` expresses uniqueness of the predecessor of a successor value.

[GraphLanguage.lean](YTheoryNIP/GraphLanguage.lean) uses Mathlib's `FirstOrder.Language`.
Its sole symbol is the binary relation `Relation.parallel`. The atomic interpretation is
equality of rows or equality of columns. First-order equality is logical equality.
The formulas use free variables only for their displayed arguments, with every quantifier
ranging over `Cell I`. The `realize_…_iff_…` theorems in that module give the semantics
of each formula before applying the order assumptions.

Theorem 3.4 uses the first-row and order formulas for the interpreted order. Step 1 of
Theorem 3.9 uses the two parameter formulas to recover the indices and uses uniqueness
in the reverse direction to recover a cell. The additional Lean formula `recovers(e,p,q)`
groups those two conditions and requires `e` to lie off the first row. Its column clause
explicitly asserts that `p` is on the first row, a fact already given for `p_j` in Step 1.
The concrete signed-vector quotient is verified below. The translation into Banach
predicates and elementarity belong to later milestones.

## Manuscript correspondence

All theorem names below are in `YTheoryNIP.CellGraph`. The index-level proofs are in
[GraphIndices.lean](YTheoryNIP/GraphIndices.lean).

| Manuscript claim | Lean formula | Lean theorem and conclusion |
| --- | --- | --- |
| Corner \(\theta_0(o)\) | `thetaCorner` | `realize_thetaCorner` identifies `(c,s(c))`. |
| First row \(\theta_P(p)\) | `thetaFirstRow` | `realize_thetaFirstRow` gives `p.row = ⊥`. The cell's defining inequality then gives `c < p.col`. |
| \(g\in C(p_j)\) | `columnBelow` | `realize_columnBelow_of_firstRow` gives `c < g.row` and `g.col = j` for a first-row parameter. |
| \(\theta_\prec(p_j,p_k)\) | `thetaEarlier` | `realize_thetaEarlier` gives both first-row conditions and `p.col < q.col` for arbitrary cells, specializing to `j < k` on the first row. |
| \(p\in P\) and \(e\parallel p\) | `columnParameter` | `realize_columnParameter_of_offFirstRow` gives `p = p_j`. |
| \(p_k\in A(e)\) | `accessible` | `realize_accessible_of_offFirstRow` gives `p.row = ⊥` and `e.row < p.col` for arbitrary `p`, specializing to `i < k` on the first row. |
| \(p=\min_\prec A(e)\) | `leastAccessible` | `realize_leastAccessible_of_offFirstRow` gives `p = p_{s(i)}`. |
| The two parameters determine the off-row cell | `recovers` | `realize_recovers_of_offFirstRow` identifies both parameters. `existsUnique_cell_of_recovers` gives a unique cell for those parameters whenever there is a witness. |

In the column `j` of `e = (i,j)`, `accessible_self_witness` supplies `g = e` to
`realize_accessible_of_offFirstRow`. It uses `parallel_refl` for the first incidence
and column equality for the second. `realize_recovers_same_parameter` checks the valuation
with the same cell in both parameter slots. It holds exactly when `j = s(i)` and
the shared parameter is `p_j`. The uniqueness theorem applies to that valuation as well.

## Dependencies and reuse

The package uses the local
[continuous-logic library](../cl_lean_library/lakefile.toml) and
[norm-formula development](../../settled/norm_formula/lean/lakefile.toml)
alongside the pinned Mathlib.

The Lemma 3.3 development has one direct Lake dependency, Mathlib v4.29.1 at
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. Both existing Lean projects use the same
Mathlib and Lean pins. The only Mathlib imports here are `Mathlib.ModelTheory.Semantics`
and `Mathlib.Order.SuccPred.Basic`.

The review of `lean/cl_lean_library` covered the typed continuous syntax, formula
continuity, and the rational Banach-ball acceptance structure. The review of
`settled/norm_formula/lean` covered the natural-number ordered-pair seminorm in
`HalfGraphSeminorm.lean`, the concrete `Y` and its predicates in `YSpace.lean` and
`YPredicates.lean`, and the ultrapower construction in `BanachUltrapower.lean`.
This milestone follows
the existing verification workflow of building, scanning sources for unfinished
proofs, and printing kernel dependencies for the public claims.

## Verification

Lean reported `Lean (version 4.29.1, arm64-apple-darwin24.6.0, commit f72c35b3f637c8c6571d353742168ab66cc22c00, Release)`.
Lake reported `Lake version 5.0.0-src+f72c35b (Lean version 4.29.1)`.

Run from this directory.

```sh
lake build
lake env lean scripts/GraphIndicesAxiomAudit.lean
rg -n --glob '*.lean' '\b(sorry|admit|axiom|sorryAx)\b' YTheoryNIP.lean YTheoryNIP scripts
```

The recorded run invoked the pinned Lake binary directly after the Elan shim
returned `Operation not permitted (os error 1)` in the sandbox. The first-party
build directory was empty at the start of the recorded build. The package used
a local copy of the pinned dependency cache.

`lake build` exited 0 with the following output.

```text
✔ [892/895] Built YTheoryNIP.GraphLanguage (1.9s)
✔ [893/895] Built YTheoryNIP.GraphIndices (1.6s)
✔ [894/895] Built YTheoryNIP (1.3s)
Build completed successfully (895 jobs).
```

The source scan produced no output and exited 1, the `rg` status for no matches.
[GraphIndicesAxiomAudit.lean](scripts/GraphIndicesAxiomAudit.lean) exited 0.
Its 32 results use only the standard Lean axioms `propext`, `Classical.choice`,
and `Quot.sound`. The exact output follows.

```text
'YTheoryNIP.CellGraph.parallel_refl' does not depend on any axioms
'YTheoryNIP.CellGraph.language' does not depend on any axioms
'YTheoryNIP.CellGraph.cellStructure' depends on axioms: [propext]
'YTheoryNIP.CellGraph.thetaCorner' depends on axioms: [propext]
'YTheoryNIP.CellGraph.thetaFirstRow' depends on axioms: [propext]
'YTheoryNIP.CellGraph.columnBelow' depends on axioms: [propext]
'YTheoryNIP.CellGraph.thetaEarlier' depends on axioms: [propext]
'YTheoryNIP.CellGraph.columnParameter' depends on axioms: [propext]
'YTheoryNIP.CellGraph.accessible' depends on axioms: [propext]
'YTheoryNIP.CellGraph.leastAccessible' depends on axioms: [propext]
'YTheoryNIP.CellGraph.recovers' depends on axioms: [propext]
'YTheoryNIP.CellGraph.realize_thetaCorner_iff_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_thetaFirstRow_iff_exists_corner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YTheoryNIP.CellGraph.realize_columnBelow_iff_incidence' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_thetaEarlier_iff_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_columnParameter_iff_incidence' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_accessible_iff_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_leastAccessible_iff_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_recovers_iff_conditions' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.firstRowCell' depends on axioms: [propext]
'YTheoryNIP.CellGraph.corner' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_thetaCorner' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_thetaFirstRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_columnBelow_of_firstRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_thetaEarlier' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_columnParameter_of_offFirstRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.accessible_self_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_accessible_of_offFirstRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_leastAccessible_of_offFirstRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_recovers_of_offFirstRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.existsUnique_cell_of_recovers' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.CellGraph.realize_recovers_same_parameter' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lemma 3.3 is verified for the manuscript's graph and order hypotheses.

## Concrete signed-vector quotient in Theorem 3.4

This milestone uses the same source snapshot recorded above. It covers the signed
pair vectors in Lemma 3.2 and the concrete quotient calculation in Theorem 3.4
(lines 1098–1119). The hashes of the entries in `arxiv/v1alt` matched before and
after this milestone.

[SignedQuotient.lean](YTheoryNIP/SignedQuotient.lean) imports
`NormFormula.Examples.HalfGraph` through a local path dependency on
`settled/norm_formula/lean`. It reuses that package's `Y`, `toHilbert`,
`basisVector`, `xVector`, `yVector`, and its comparison of the Banach and
Hilbert norms. The manuscript's `Y` is the full natural-number-indexed
renorming, including the least column coordinate. Lean uses `ℕ` with
least index `0`, with the paper's first index corresponding to `0`.

| Manuscript claim | Lean endpoints in `YTheoryNIP.SignedQuotient` |
| --- | --- |
| Positive pair vectors and their two signs | `pairVector`, `SignedVector`, `norm_pairVector`, `norm_signedVector_le_two` |
| Sign equivalence and the cell-to-class bijection | `signSetoid`, `SignClass`, `classOf`, `classOf_bijective` |
| Truncated Hilbert distance on sign classes | `delta`, `delta_mk`, `delta_classOf`, `delta_eq_discrete`, `delta_eq_one_iff` |
| Inner products, sign-invariant incidence, and reflexivity | `inner_pairVector`, `mu`, `mu_mk`, `mu_classOf`, `mu_classOf_eq_one_iff`, `mu_self` |
| Transport of the graph formulas | `classStructure`, `graphEquiv`, `realize_on_classes` |

`delta_eq_discrete` evaluates the descended distance on all classes, with
value zero on the diagonal and one off it. `mu_classOf` gives an exact
zero-or-one evaluation, including when both coordinates agree.
`realize_on_classes` applies to arbitrary first-order formulas and assignments.
In particular it transports the corner, first row, first-row order,
column restriction, accessibility and least accessibility, and the combined
recovery formula, including when both parameter slots use the same class.

### Obligations at the end of the concrete quotient milestone

- **Lemma 3.1.** Prove the bounded-sort infimum identity for the Hilbert norm
  squared in the pure Banach language, including the estimate using successive
  coordinate pairs. Use the identity, polarization, and the norm comparison
  to obtain the Hilbert norm, inner product, and `q` uniformly and verify
  their transferred identities in models of the complete theory.
- **Lemma 3.2.** Prove the concrete Hilbert distance identity for the signed
  vectors. Transfer its Lipschitz and approximate-nearest-point identities and
  use completeness to show that the predicate measures distance to its zero
  set in every model. Formalize uniform restricted suprema and infima over
  that zero set.
- **Theorem 3.4.** With those definability results, transfer the zero-or-one
  predicates, translate graph equality and incidence and the classical
  connectives and quantifiers into Banach predicates, and prove the
  interpreted order and elementary-embedding conclusions.

### Concrete quotient verification

The pinned v4.29.1 Lake binary ran `lake build` and exited 0.

```text
✔ [2343/2345] Built YTheoryNIP.SignedQuotient (3.4s)
✔ [2344/2345] Built YTheoryNIP (2.1s)
Build completed successfully (2345 jobs).
```

The source scan above exited 1 with no matches. The Lemma 3.3 audit also
exited 0 on this build. Run the additional quotient audit from this package.

```sh
lake env lean scripts/SignedQuotientAxiomAudit.lean
```

The audit exited 0. All 22 declarations report only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.

```text
'YTheoryNIP.SignedQuotient.pairVector' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.inner_pairVector' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.norm_pairVector' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.SignedVector' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.norm_signedVector_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.signSetoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.SignClass' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.classOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.classOf_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.delta' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.delta_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.delta_classOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.delta_eq_discrete' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.delta_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.mu' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.mu_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.mu_classOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.mu_classOf_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.mu_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.classStructure' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.graphEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'YTheoryNIP.SignedQuotient.realize_on_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Theorem 3.9, Step 1

See [STEP_1_VERIFICATION.md](STEP_1_VERIFICATION.md) for the Step 1 theorem, its hypotheses, and the build and axiom audit.

## Theorem 3.9, Step 2

See [STEP_2_VERIFICATION.md](STEP_2_VERIFICATION.md) for the orthogonal decomposition, the conditional classification theorem, and its audit.

## Lemma 3.8 and Theorem 3.9, Step 3

See [STEP_3_VERIFICATION.md](STEP_3_VERIFICATION.md) for the canonical elementary inclusions, the Step 3 assembly with the Lemma 3.7 input, and the audit.

## Lemma 3.7

See [LEMMA_3_7_BACK_AND_FORTH.md](LEMMA_3_7_BACK_AND_FORTH.md) for the two conclusions of Lemma 3.7 by countable back-and-forth and the resulting Step 3 theorem. [LEMMA_3_7_VERIFICATION.md](LEMMA_3_7_VERIFICATION.md) records the earlier ultrapower relabeling proof with a supplied order ultrapower isomorphism.

## Theorem 3.9, Step 4

[STEP_4_VERIFICATION.md](STEP_4_VERIFICATION.md) records the two isometry criteria,
the identification of the interpreted order and the Hilbert kernel, and the
build and axiom audit.

## Theorem 3.9, unconditional classification

[THEOREM_3_9_VERIFICATION.md](THEOREM_3_9_VERIFICATION.md) records the elementary
embedding into an ultrapower of the concrete model, the assembled classification,
and the final build and axiom audit.

## Decomposition into convex blocks

[INDEX_BLOCKS_VERIFICATION.md](INDEX_BLOCKS_VERIFICATION.md) records the
finite-interval quotient, the order isomorphism with the block sum, and the
build and axiom audit.

## Separable spectrum

[SEPARABLE_SPECTRUM_VERIFICATION.md](SEPARABLE_SPECTRUM_VERIFICATION.md)
records the continuum lower and upper bounds for the isometry classes
of separable models and their build and axiom audit.

## Prime model

[PRIME_MODEL_VERIFICATION.md](PRIME_MODEL_VERIFICATION.md) records the
separable elementary hull, the canonical initial-coordinate inclusion, the
existence and uniqueness theorems, and their build and axiom audit.

## Theorem 3.13, elementary embeddings of separable models

[THEOREM_3_13_VERIFICATION.md](THEOREM_3_13_VERIFICATION.md) records the
unique normal form, elementarity of the prescribed map by finite
back-and-forth, and the build and axiom audit.

## Algebraic and definable closure

[ALGEBRAIC_CLOSURE_VERIFICATION.md](ALGEBRAIC_CLOSURE_VERIFICATION.md)
records the comparison of prime embeddings, the closure equalities for every
rational ball, and the build and axiom audit.

## Automorphism group

[AUTOMORPHISM_GROUP_VERIFICATION.md](AUTOMORPHISM_GROUP_VERIFICATION.md)
records the multiplicative normal form, the topological group isomorphism,
and the build and axiom audit.

## Automorphisms of the index order

[ORDER_BLOCK_AUTOMORPHISMS_VERIFICATION.md](ORDER_BLOCK_AUTOMORPHISMS_VERIFICATION.md)
records the target-indexed translation action on the convex blocks, the
topological semidirect product, and the build and axiom audit.

## Elementary embeddings of countable index orders

[INDEX_EMBEDDINGS_VERIFICATION.md](INDEX_EMBEDDINGS_VERIFICATION.md)
records the block normal form, the finite order-type argument, the
Theorem 3.13 Banach realization, and the build and axiom audit.

## Strong separability of bounded norm types

[STRONG_SEPARABILITY_VERIFICATION.md](STRONG_SEPARABILITY_VERIFICATION.md)
records the criterion by scatteredness of the noninitial block order, the
continuum-sized separated family, and the build and axiom audit.

[NORM_TYPE_REPRESENTATION_VERIFICATION.md](NORM_TYPE_REPRESENTATION_VERIFICATION.md)
records the weak-pair limit and the explicit Hilbert and monotone-function
representation of every bounded norm type.

## Failure of quantifier elimination

[NO_QUANTIFIER_ELIMINATION_VERIFICATION.md](NO_QUANTIFIER_ELIMINATION_VERIFICATION.md)
records the two unit-ball witnesses, uniform definability of the separating
predicate, and the obstruction in the pure and expanded languages.

## Strict order property

[STRICT_ORDER_PROPERTY_VERIFICATION.md](STRICT_ORDER_PROPERTY_VERIFICATION.md)
records the quantifier-free formula, the exact margin, and the transfer
of monotonicity to the whole radius-two sort of an elementary extension.

## Uniform approximation of formula values

[FORMULA_APPROXIMATION_VERIFICATION.md](FORMULA_APPROXIMATION_VERIFICATION.md)
records the truncated-gap restriction, the full Hilbert Gram-matrix
argument in the ultrapower, and the resulting approximation for arbitrary
pure rational Banach-ball formulas.

## Determined subsets and the full NIP theorem

[FULL_NIP_VERIFICATION.md](FULL_NIP_VERIFICATION.md)
records the polynomial bound between two thresholds, finite-pattern
transfer, and NIP for all formulas of the complete pure Banach-ball theory.

## Uniform definability of the signed first row

[SIGNED_FIRST_ROW_VERIFICATION.md](SIGNED_FIRST_ROW_VERIFICATION.md)
records the restricted quantifiers, the Hilbert and Banach distance
predicates on all rational ball sorts, and the zero-set characterizations.

## Auxiliary Hilbert-and-index interpretation

[AUXILIARY_INTERPRETATION_VERIFICATION.md](AUXILIARY_INTERPRETATION_VERIFICATION.md)
records the interpreted Banach-ball structures, the completed ultraproduct
comparison, and the hypotheses of the verified orbit calculation.
