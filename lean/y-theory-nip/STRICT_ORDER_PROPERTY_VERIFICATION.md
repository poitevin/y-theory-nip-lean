# A quantifier-free SOP witness

## Source snapshot

This verification covers Appendix B, `thm:SOP` in
`unsettled/y_theory_nip/arxiv/v1alt/main.tex`. The SHA-256 of
`main.tex` is `0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.

## Paper-to-Lean correspondence

All endpoints in the table are in `YTheoryNIP.StrictOrderProperty`.

| Manuscript claim | Lean endpoint |
| --- | --- |
| The two shifts of the designated column determine the two seminorms | `q_add_column`, `q_sub_column` |
| The formula for \(G_t(x,F_j)\), and cancellation of the constant 44 | `G_column`, `column_difference` |
| The displayed pure Banach formula on the two radius-two sorts, with the advertised range | `sopFormula`, `sopFormula_quantifierFree`, `eval_sopFormula`, `sopFormula_bounds` |
| The formula value at a designated column is one half plus the row spread divided by 500 | `eval_column` |
| The sequence is pointwise monotone and has the exact margin | `concrete_monotone`, `concrete_margin` |
| The universally quantified comparison is equivalent to pointwise comparison on the whole ball | `compareFormula_eq_zero_iff` |
| The specified sequences still witness SOP in an elementary extension | `monotone_of_elementary`, `margin_of_elementary`, `sop_of_elementary` |
| The complete theory of the concrete rational-ball model has a quantifier-free SOP witness | `theoryY_sop` |

The formula has free variable sorts `B₂, B₂` in the pure rational
Banach-ball language. Multiplication by the rational numbers 5 and 6
and addition produce terms in `B₁₂` and `B₁₄`, respectively. The
four norm atoms are normalized distances to zero. The connective
rescales those distances back to norms and performs the displayed
arithmetic. Its truth-value clamp is inactive on the concrete balls,
where the values lie between `168/1000` and `848/1000`. Syntactic
quantifier-freeness uses the predicate from the Appendix A verification.

The analytic calculation uses nonempty finite ranges `Finset.range j`
for the preceding rows. It proves the column identity for any real
`t > 4` and any column `j > 0` in the zero-based coordinates. A
competitor from an unperturbed column is bounded by 2, and the selected
maximum or minimum is attained at a preceding row. The basis-vector
spread calculation uses `1 < j`, so the initial range always includes
an entry equal to zero. The paper's sequences are `a i = F_(i+2)` and
`b i = E_(i+1)` in zero-based indexing. Both consist of actual elements
of the closed rational ball of radius 2.

The theorem `theoryY_sop.{u}` has no mathematical hypotheses and supplies
the witness in a model of `theoryY` in each carrier universe `u`.
It uses the canonical elementary map to the carrier lift of the
concrete model. The two sequences are the images of the original
sequences in that lift, with the same quantifier-free formula and
margin `1 / 500`. The transfer statement `sop_of_elementary` takes any
target prestructure in the same
pure language, in any carrier universe, and a given elementary
embedding of the concrete `Y` into that target. It uses the images of
the specified sequences, with comparison against every element of
the target's radius-two sort. The proof transfers the zero value of
the supremum of the positive difference for each adjacent parameter
pair. No saturation or existence of a monster model is an extra
hypothesis of that transfer.

## Package build

Lean and Mathlib retain the v4.29.1 pins. From the package directory,
`lake build` exited 0.

```text
Build completed successfully (8473 jobs).
```

## Axiom audit

`lake env lean scripts/StrictOrderPropertyAxiomAudit.lean` exited 0.
All 29 audited declarations report only `propext`, `Classical.choice`,
and `Quot.sound`. There are no placeholder dependencies or custom axioms.

## Manuscript integrity

The before and after SHA-256 manifests agree for all ten entries in
`v1alt`, including the contents reached through the bibliography symlink.
