# Decomposition into convex blocks

The source is `lem:index-block-form` in `../arxiv/v1alt/main.tex`, lines
1496–1525. Its SHA-256 is
`0292f5aa18ad7b11ed7cf93552cd6b98e6cc3a90b6b6958cbf7e86afa930c297`.

## Paper-to-Lean correspondence

All endpoints in the table are in `YTheoryNIP.IndexBlocks`.

| Manuscript claim | Lean endpoint |
| --- | --- |
| The unordered closed interval between two indices is finite | `Related`, defined using `Set.uIcc` and `Set.Finite` |
| The finite-interval relation is an equivalence with convex classes | `related_equivalence`, `related_convex`, and `block_convex` for the quotient fibers |
| The quotient is ordered in the order of its classes | `blockLinearOrder`, `blockOf_eq_iff`, and `blockOf_lt_iff` |
| A class consists of precisely the points reachable by finite successor or predecessor steps | `related_iff_steps`, using the reflexive transitive closure of the symmetric cover relation |
| The least class consists of the finite successors of the least point and has type `ω` | `initial_iff_succ_iterate` and `initialIso` |
| Each noninitial block has type `ℤ` | `noninitialIso` |
| The noninitial block order is countable when the original order is countable | `noninitialBlocksCountable` |
| The order has the stated block-sum decomposition | `decomposition_modelsNat`, specializing `decomposition` |
| The isomorphism assigns each summand to its actual quotient class | `decomposition_symm_inl_block` and `decomposition_symm_inr_block` |

`BlockOrder I` is the quotient by `blockSetoid I`. Mathlib supplies the
linear order on a quotient by convex classes. Each block is the subtype of
indices mapping to one class. It is locally finite because an interval in
that subtype maps into a finite ambient interval. Covers inside a block
are ambient covers by convexity. The proof uses Mathlib's classification
of locally finite linear orders by their endpoints. Ambient successors
stay in each block, and the immediate predecessor of any point in a
noninitial block stays in that block.

The manuscript's `ω + ∑ b : B_I, ℤ` is represented by
`ℕ ⊕ₗ (NoninitialBlocks I ×ₗ ℤ)`. Here `NoninitialBlocks I` consists of
quotient classes strictly above the least class, and `×ₗ` orders first by
class and then by integer coordinate.

`decomposition_modelsNat` takes `J : Type u` for any universe `u`, `[LinearOrder J]`,
and `h : OrderPresentation.ModelsNat J`. It uses the canonical least
point from `h`, derives the successor order and absence of a greatest
point, and uses the universe-polymorphic
`OrderPresentation.exists_predecessor`. Countability is needed only for
the separate conclusion that the order of noninitial blocks is countable.
The ordered-sum isomorphism has its source and target in the same universe
as `J`. The audited signature is shown here with short names.

```lean
IndexBlocks.decomposition_modelsNat {J : Type u} [LinearOrder J]
    (h : OrderPresentation.ModelsNat J) :
    letI := OrderPresentation.orderBotOfModelsNat h
    J ≃o IndexBlocks.OrderSum J
```

## Build

Lean and Mathlib are pinned to `v4.29.1`. The Mathlib manifest revision is
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`.

```text
$ lake build
Build completed successfully (8473 jobs).
```

The command exited with status 0.

## Axiom audit

`lake env lean scripts/IndexBlocksAxiomAudit.lean` exited with status 0.
All 16 `#print axioms` commands, including the predecessor theorem,
reported exactly
`[propext, Classical.choice.{u}, Quot.sound.{u}]`. The audit found no
`sorryAx` or custom axioms. The script also prints the main endpoint
signatures with universe levels.

## Source snapshot

All ten SHA-256 checks against the starting snapshot passed, including
the shared bibliography through its symlink. The `v1alt` directory was
read-only throughout the verification.
