import YTheoryNIP.StepOneBallUltrapower
import ContinuousLogic.Examples.BanachBallElementary

/-! Sortwise agreement of the analytic and the completed many-sorted ultrapowers. -/

namespace YTheoryNIP.StepOne

open Filter Set ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open NormFormula NormFormula.BanachUltrapower NormFormula.HalfGraph
open scoped NNReal ENNReal Topology

noncomputable section

variable {Ω : Type*} (U : Ultrafilter Ω)

theorem norm_ballToBanach_le (R : ℚ≥0) (x : (ballPower U).Carrier R) :
    ‖ballToBanach U R x‖ ≤ (R : ℝ) :=
  BanachBallPower.norm_ballToBanach_le U Y R x

theorem range_ballToBanach (R : ℚ≥0) :
    Set.range (ballToBanach U R) = Metric.closedBall 0 (R : ℝ) :=
  BanachBallPower.range_ballToBanach U Y R

abbrev ballPowerSortEquiv := BanachBallPower.ballPowerSortEquiv U Y

abbrev analyticPowerPre : Prestructure language := BanachBallPower.analyticPowerPre U Y

abbrev ballPowerIso := BanachBallPower.ballPowerIso U Y

end
end YTheoryNIP.StepOne
