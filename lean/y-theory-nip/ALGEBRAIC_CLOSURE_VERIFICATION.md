# Corollary “Algebraic and definable closure”

The source is `cor:algebraic-closure` in `../arxiv/v1alt/main.tex`, lines
1718–1755. The SHA-256 of `main.tex` is
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.

## Paper-to-Lean correspondence

All project names below are relative to `YTheoryNIP`.

| Manuscript claim | Lean endpoint |
| --- | --- |
| A common closed separable elementary submodel contains the two prime images | `BanachSkolem.WithParameters.subspace`, `seed_mem`, `subspace_complete`, `subspace_separable`, `subspaceElementary`. In the proof of `PrimeOrbits.embeddings_agree_sign`, the seeds interleave dense sequences of the two images in each rational ball. |
| The two prime embeddings agree up to a single sign | `PrimeOrbits.embeddings_agree_sign`, using Theorems 3.9 and 3.13. Both normal-form order embeddings out of `ℕ` agree by preservation of the least point and successor. The prime presentation has zero Hilbert summand. |
| An automorphism acts by one sign on the prime image, with orbit consisting of both signs | `PrimeOrbits.automorphism_on_prime`, `PrimeOrbits.negation`, `PrimeOrbits.prime_orbit` |
| Algebraic closure of parameters from the prime model lies in its image | `PrimeClosure.algebraic_subset_range`, using `ContinuousLogic.ElementaryEmbedding.parameterImage_algebraicClosure` |
| Empty-set algebraic closure equals the prime image | `PrimeClosure.acl_empty`, using compactness of the two-point orbit |
| Empty-set definable closure consists of the named zero | `PrimeClosure.dcl_empty`, using invariance under negation and the closed term for zero |
| Both closures over every nonzero point of the prime image equal that image | `PrimeClosure.dcl_point`, `PrimeClosure.acl_point` |
| The three conclusions for every radius and each nonzero singleton from the prime image | `PrimeClosure.cor_algebraic_closure` |

## Language, sorts, and hypotheses

The combined endpoint is about the library's `ContinuousLogic.algebraicClosure`
and `ContinuousLogic.definableClosure` in the pure rational Banach-ball
language. Sort `s : ℚ≥0` is the actual closed ball of radius `s`, including
the zero-radius ball. Given the elementary embedding `e` of
`PrimeModel.PrimeSpace = StepThree.Base ℕ`, the manuscript's `Y₀` is
`Set.range (e s)` at sort `s`. The theorem takes an ambient parameter
`a : RationalNormBall M r` for any `r`. The family `oneParameter a` names
that parameter at sort `r`. The hypothesis `a.val ≠ 0` is nonzeroness
in the ambient Banach space.

The ambient space `M : Type u` is a complete real normed space, with
arbitrary carrier universe `u`. Its actual rational-ball structure must
be `κ`-saturated and `κ`-strongly homogeneous for a cardinal
`κ : Cardinal.{u}` with `ℵ₁ ≤ κ`. These are the monster hypotheses used by
the library's compact-orbit and fixed-point characterizations. The empty
and singleton parameter families are proved small. The supplied
elementary embedding implies that `M` models `theoryY`; conversely
`PrimeModel.exists_primeEmbedding` supplies such an embedding from
modelhood. The result concerns any such prime embedding.

The two-embedding comparison and prime-orbit theorems only use
completeness of the ambient Banach space and the supplied embeddings.
The local separable submodel is shrunk to `Type 0` before applying the
classification through `PrimeModel.exists_presentation_of_separable`.
The transport endpoint `algebraic_subset_range` uses completeness of both
sets of rational balls. The endpoint `dcl_empty` holds in any real
normed space, using only the constant term and negation.

## Package build

Lean and Mathlib retain the v4.29.1 pins. The Mathlib revision is
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. From this package directory,
`lake build` exited 0.

```text
Build completed successfully (8412 jobs).
```

The SHA-256 manifests match for all ten `v1alt` entries, including the
contents reached through the bibliography symlink.

## Axiom audit

`lake env lean scripts/PrimeClosureAxiomAudit.lean` exited 0. It prints
the main signatures and audits 26 declarations. Every `#print axioms`
output listed exactly `propext`, `Classical.choice`, and `Quot.sound`.
There are no placeholder dependencies or custom axioms.
