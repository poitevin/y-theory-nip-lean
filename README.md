# Separable models of an NIP Banach space theory in Lean

This is the Lean 4 companion to [*Separable models of an NIP Banach space
theory* (arXiv:2611.33260v1)](https://arxiv.org/abs/2611.33260v1) by Karim
Khanaki and Pedro Poitevin.

The [manuscript verification checklist](lean/y-theory-nip/MANUSCRIPT_VERIFICATION.md)
maps all 31 numbered results to Lean declarations and states their scope.
The formalization uses the rational Banach-ball presentation of continuous
logic. Some Lean proofs use different arguments from the manuscript, including
where the manuscript invokes a common ultrapower.

## Main results in Lean

| Result | Declaration |
| --- | --- |
| NIP of the complete pure Banach theory | [`FullNIP.theoryY_nip`](lean/y-theory-nip/YTheoryNIP/FullNIP.lean#L69) |
| Recovery of the index order | [`IntrinsicFormula.concreteOrderIso`](lean/y-theory-nip/YTheoryNIP/OrderInterpretation.lean#L87) |
| Classification of separable models | [`Classification.theorem3_9_original`](lean/y-theory-nip/YTheoryNIP/Classification.lean#L263) |
| Description of elementary embeddings | [`EmbeddingNormalForm.converse_bijective`](lean/y-theory-nip/YTheoryNIP/EmbeddingNormalForm.lean#L452) |
| Strong separability of bounded norm types | [`StrongSeparability.strong_types_classified`](lean/y-theory-nip/YTheoryNIP/StrongSeparability.lean#L113) |

The [main library](lean/y-theory-nip/YTheoryNIP.lean) imports the formalization.

## Build and check

Install [Elan](https://github.com/leanprover/elan) and Git. From the repository
root, run:

```sh
cd lean/y-theory-nip
lake exe cache get
lake build
```

Lake uses Lean 4.29.1 and Mathlib v4.29.1. The toolchain file and Lake
manifest pin the versions. The first build needs internet access for Elan,
the pinned Git dependencies, and Mathlib's build cache. The local
[continuous-logic library](lean/cl_lean_library/lakefile.toml) and
[norm-formula formalization](settled/norm_formula/lean/lakefile.toml) are
included in the paths expected by Lake. The bundled copies contain the
modules imported by the manuscript package and its audit scripts. The
full libraries are maintained separately. The dependency fingerprints in
the manuscript checklist describe the original audit snapshots.

To check the declarations and print their kernel axiom dependencies, run
these commands from the same directory. The first command builds the
norm-formula theorem imported by the manuscript audit.

```sh
lake build +NormFormula.ModelTheory.YTheorem
lake env lean scripts/ManuscriptAxiomAudit.lean
lake env lean scripts/WeakPairLimitFullSpaceAudit.lean
```

The release audit reported only the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`.

## License

The formalization and the bundled continuous-logic and norm-formula
packages are available under the [Apache License, Version 2.0](LICENSE).
