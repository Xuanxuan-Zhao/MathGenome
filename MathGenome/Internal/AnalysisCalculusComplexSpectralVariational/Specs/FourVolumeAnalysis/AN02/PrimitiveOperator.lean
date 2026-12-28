import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Specs.FourVolumeAnalysis.AN02

/-- The primitive operator, characterized using every representative agreeing
with the input on the closed unit interval. -/
def existsPrimitiveOperator : Prop :=
  ∃ V : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ),
    (∀ (v : C(unitInterval, ℝ)) (f : ℝ → ℝ), (∀ x : unitInterval, f x = v x) →
      ∀ t : unitInterval, V v t = ∫ x in (0 : ℝ)..(t : ℝ), f x) ∧
    (∀ (v : C(unitInterval, ℝ)) (s t : unitInterval),
      |V v t - V v s| ≤ |(t : ℝ) - (s : ℝ)| * ‖v‖) ∧
    ‖V‖ ≤ 1

end Specs.FourVolumeAnalysis.AN02
