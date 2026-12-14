import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Compactness.Compact

/-! The bounded scalar ultralimit used to define the Banach ultrapower norm. -/

namespace NormFormula.ContinuousLogic

noncomputable section

open Filter
open scoped Topology

universe κ

/-- The range of the normalized norms. -/
abbrev TruthValue := Set.Icc (0 : ℝ) 1

/-- The canonical limit of a truth-value family along an arbitrary
ultrafilter. -/
def ultralimitAlong {ι : Type κ} (U : Ultrafilter ι)
    (values : ι → TruthValue) : TruthValue :=
  (U.map values).lim

/-- Every truth-value family converges to its canonical ultralimit. -/
theorem tendsto_ultralimitAlong {ι : Type κ} (U : Ultrafilter ι)
    (values : ι → TruthValue) :
    Tendsto values U (𝓝 (ultralimitAlong U values)) := by
  rw [Tendsto, ← Ultrafilter.coe_map]
  exact (U.map values).le_nhds_lim

end

end NormFormula.ContinuousLogic
