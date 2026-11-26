# Failure of quantifier elimination

## Source snapshot

This verification covers Appendix A, `cor:no-QE` in
`unsettled/y_theory_nip/arxiv/v1alt/main.tex`. The SHA-256 of `main.tex`
is `0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.

## Paper-to-Lean correspondence

The main endpoints are in `YTheoryNIP.QuantifierElimination`.

| Manuscript claim | Lean endpoint |
| --- | --- |
| The two concrete test vectors have Banach norm one and Hilbert norm and seminorm equal to `1 / Real.sqrt 2` | `norm_rowPoint`, `hilbert_norm_rowPoint`, `q_rowPoint` |
| Their quantifier-free types agree | `pure_qf_agrees`, `expanded_qf_agrees` |
| The signed first row is available as a domain of uniformly definable suprema | `YTheoryNIP.IntrinsicFormula.uniformlyDefinable_signedFirstRowSup` |
| The absolute Hilbert-inner-product test distinguishes the vectors | `rowTest_definable`, `rowTest_value`, `exists_separating_formula` |
| No quantifier-free formula uniformly approximates the witness on the concrete model | `no_qe_pure`, `no_qe_expanded` |
| The complete theory fails quantifier elimination in both languages | `theoryY_no_qe`, `expandedTheory_no_qe` |

The witnesses are `rowPoint 0` and `rowPoint 1`, the manuscript's
`a₁` and `a₂` in zero-based indexing, as elements of the actual closed
rational unit ball. The pure language has the sorts, operations, and
normalized metric of the package's existing rational Banach-ball
presentation. The expansion keeps these and adds a unary symbol for
each of the Hilbert norm and the seminorm at every rational radius
`R`. The concrete interpretation divides each by `R+1` to obtain a truth
value without losing information. Its symbol controls use the Banach
metric. `IsQuantifierFree` is a syntactic condition on the actual
continuous formula type. Its atoms include every well-sorted metric
or predicate atom. Arbitrary finitary connectives are allowed.

The term calculation includes inclusion, zero, negation, addition, and
multiplication by rational scalars. On the two inputs, every one-variable
term evaluates to the same scalar multiple of the respective input.
The three equal norms then give atomic agreement. Induction through the
connectives gives quantifier-free agreement.

For separation, the translated classical first-row formula gives a
Boolean selector on the intrinsic signed pairs. Taking the minimum with
this selector makes all other representatives contribute zero to a
supremum. This gives uniform definability from the existing restricted
supremum over the signed pairs. In the concrete model the selected vectors
are exactly the signed pairs whose row index is zero. Polarization gives
the absolute inner product test, encoded into the truth interval.
Its values at the two test vectors are exactly `1/2` and `0`.
Uniform definability at error `1/8` gives a pure formula whose values
differ by more than `1/4`. Every quantifier-free competitor therefore
has error more than `1/8` on at least one input. `liftFormula_eval`
checks that the same pure formula has the same values in the expansion.

The theory endpoints `theoryY_no_qe.{u}` and `expandedTheory_no_qe.{u}`
negate `UniformQuantifierElimination.{u}` for `IntrinsicFormula.theoryY`
and `Theory.completeTheory expandedY` respectively, for each carrier
universe `u`. The property quantifies over all finite sorted contexts,
positive real errors, and prestructure models of the theory in that
universe. The signature and formula types are fixed.

The proof uses the canonical elementary map to the continuous-logic
carrier lift of the concrete model. The lifted model satisfies the
same complete theory. Applying a proposed approximation to the lifted
assignment and pulling both formula values back gives the same
(1/8) error obstruction on the two original test inputs. The
theory endpoints have no mathematical hypotheses. The Hilbert and
Banach distance predicates for the signed first row are separate
claims of `cor:first-row-definable`.

## Package build

The Lean and Mathlib v4.29.1 pins were retained. `lake build` exited 0.

```text
Build completed successfully (8473 jobs).
```

## Axiom audit

`lake env lean scripts/NoQuantifierEliminationAxiomAudit.lean` exited 0.
All 21 audited declarations report only `propext`, `Classical.choice`,
and `Quot.sound`. There are no placeholder dependencies or custom
axioms.

## Manuscript integrity

The before and after SHA-256 manifests match for all ten entries in
`v1alt`, including the contents reached by the bibliography symlink.
