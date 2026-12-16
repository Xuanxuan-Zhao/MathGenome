import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Process
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.TwistProcessSpec

noncomputable section

/-- Lebesgue probability on the open unit interval, viewed as a measure on ℝ. -/
def unitIntervalUniform : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Set.Ioo (0 : ℝ) 1), ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    simp⟩⟩

/-- One uniform sample supplies the phase at every site. -/
def limitLaw (t : ℝ) (z : Circle) : ProcessSpec.ProcessLaw Circle :=
  unitIntervalUniform.map (fun v _ ↦ z * Circle.exp (t * Real.log v))

abbrev limitLawType := ℝ → Circle → ProcessSpec.ProcessLaw Circle

def convergenceStatement : Prop :=
  ∀ (t : ℝ), t ≠ 0 → ∀ (N : ℕ → ℕ+) (z : Circle),
    Tendsto (fun j ↦ (N j : ℕ)) atTop atTop →
    Tendsto (fun j ↦ Phase.twist t (N j : ℕ)) atTop (𝓝 z) →
    ProcessSpec.IsShiftLimitAlong (fun _ ↦ (Phase.twist t).circleExtend) N (limitLaw t z)

end

end ShiftLimits.TwistProcessSpec
