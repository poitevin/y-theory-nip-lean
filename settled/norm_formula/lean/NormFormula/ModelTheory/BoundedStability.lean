import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Sequences

/-! Double-limit definitions used for the half-graph in `Y`. -/

namespace NormFormula

open Filter
open scoped Topology

/-- A scalar function of two natural-number variables has a successive limit
in the order “second variable first, then first variable”. -/
def HasSuccessiveLimit (F : ℕ → ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ inner : ℕ → ℝ,
    (∀ m, Tendsto (fun n ↦ F m n) atTop (𝓝 (inner m))) ∧
      Tendsto inner atTop (𝓝 a)

/-- A real-valued binary function is stable on bounded sets when its two
successive limits agree for every pair of norm-bounded sequences whenever
both limits exist.

This is the concrete double-limit property corresponding to stability on all
fixed ball sorts of a Banach structure. -/
def IsStableOnBounded {X Y : Type*} [Norm X] [Norm Y]
    (value : X → Y → ℝ) : Prop :=
  ∀ (xSeq : ℕ → X) (ySeq : ℕ → Y) (Cx Cy firstLimit secondLimit : ℝ),
    (∀ m, ‖xSeq m‖ ≤ Cx) →
    (∀ n, ‖ySeq n‖ ≤ Cy) →
    HasSuccessiveLimit (fun m n ↦ value (xSeq m) (ySeq n)) firstLimit →
    HasSuccessiveLimit (fun n m ↦ value (xSeq m) (ySeq n)) secondLimit →
    firstLimit = secondLimit

end NormFormula
