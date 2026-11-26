# Theorem 3.9, Step 4

The source is “Step 4. Isometry invariants” under `thm:separable-classification` in
`../arxiv/v1alt/main.tex`, lines 1470–1493. The SHA-256 of `main.tex` is
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.

## Paper-to-Lean correspondence

The endpoints in the table are in `YTheoryNIP.StepFour` unless qualified otherwise.

| Manuscript argument | Lean endpoint |
| --- | --- |
| The intrinsic Hilbert norm and seminorm agree with the coordinate model | `eval_hilbertSquareFormula_sum` on each positive rational Banach-ball sort, then `recover_h_sum` and `recover_q_sum` on the whole space |
| Signed pairs are Hilbert unit vectors with pairwise distance at least one | `pair_norm`, `signedPairs_separated`, `signedPairs_closed` |
| Squared distance to the signed pairs gives the intrinsic signed zero set | `infDist_signedPairs_sq` in the underlying Hilbert sum and `edgeValue_sum`, `edge_zero_iff_signedPair` on the Banach sort `B₂` |
| The sign quotient is the reflexive cell graph, and successor identifies the first row with the indexing order | `sumGraphIso`, `successorColumnsIso`, `sumOrderIso` |
| The common-column argument gives a trivial coordinate kernel, so the intrinsic kernel is the Hilbert summand | `coordinate_q_zero_iff`, `recover_q_zero_iff`, `summandKernelIso`, `summand_dimension`, `kernel_norm` |
| A surjective real-linear Banach isometry preserves the intrinsic quantities, order, and kernel | `recover_map`, `interpretedOrderIso`, `kernelIso`, `invariants_of_isometry` |
| Equal Hilbert dimensions give a Hilbert isometry, and reindexing preserves the augmented norm | `YTheoryNIP.HilbertDimension.nonempty_iso_iff`, `relabelSum` |
| Both directions of the isometry criterion | `stepFour` for the original orders and Hilbert summands, `intrinsic_isometry_iff` for the interpreted orders and intrinsic kernels |

`OmittedColumn.BanachSum I K` uses the actual augmented norm on the Hilbert
product of the omitted-column coordinates and `K`. The norm-recovery proof pads
the omitted column with a zero to apply the already verified symmetric second
difference on the manuscript's zero-column slice. The signed-distance proof
takes the supremum of absolute inner products over the sign-symmetric family,
which equals the supremum of the unmodified inner products over that family.

The intrinsic predicates use the pure rational Banach-ball language. The
interpreted first row is a classical structure with one binary strict-order
relation. The kernel is a closed real submodule of the recovered Hilbert
carrier, and its Hilbert norm equals the restricted Banach norm.
`kernelDimension` uses the complete-space structure supplied by
`kernelComplete`.
`HilbertDimension.dimension` is the cardinality of an orthonormal Hilbert
basis. `HilbertDimension.basis_card` proves independence of the basis in the
separable case. The finite case includes the zero space.

`stepFour` takes two countable linear orders at `Type` with
`OrderPresentation.ModelsNat` and two complete separable real Hilbert spaces at
`Type`. It derives the least points, the absence of maximal points, and
immediate successors from the order theory. The forward implication derives
modelhood of the concrete sums via `Lemma37.stepThree`. The theorem states an
iff between the existence of a surjective real-linear Banach isometry and the
conjunction of an order isomorphism and equality of the Hilbert dimensions.
`intrinsic_isometry_iff` takes the concrete models' theory proofs explicitly
so its statement can name the interpreted structures and intrinsic kernels.

## Build

Lean and Mathlib are pinned to `v4.29.1`. The Mathlib manifest revision is
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`.

```text
$ lake build
✔ [8354/8356] Built YTheoryNIP.StepFour (13s)
✔ [8355/8356] Built YTheoryNIP (4.4s)
Build completed successfully (8356 jobs).
```

The build exited with status 0.

## Axiom audit

`lake env lean scripts/StepFourAxiomAudit.lean` exited with status 0.
Each of the 30 `#print axioms` commands reported exactly
`[propext, Classical.choice.{u}, Quot.sound.{u}]`. The audit found no
`sorryAx` or project axioms. The script also prints the signatures of the
two criteria and the order and kernel isomorphisms.


## Manuscript directory check

The `v1alt` directory was read-only for this work. The regular files matched
the starting SHA-256 snapshot. The link
`v1alt/bibliography.bib → ../../../../settled/bibliography.bib` kept its target
path. Following the link, the shared target's SHA-256 changed from
`d591714de52f67525e54704079176a3c0bbe8c709106af01f8682c863c659b92` to
`30741181f65c4b168f386d19217ce942942bc15a39047d23d0d78a1c0888b3c9`
at the final check.
