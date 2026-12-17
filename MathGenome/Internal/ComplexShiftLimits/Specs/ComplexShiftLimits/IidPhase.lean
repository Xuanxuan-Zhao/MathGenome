import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Noise

open MeasureTheory
open ShiftLimits.ProcessSpec (iid circleHaar)

namespace ComplexShiftLimits.IidPhaseSpec

noncomputable section

/-- Uniform probability on the subgroup of (r)th roots of unity. -/
def unityMarginal (r : ℕ+) : ProbabilityMeasure Circle :=
  ⟨NoiseSpec.rootKernel r 1, inferInstance⟩

/-- The iid laws of fixed completely multiplicative phases, with full-cutoff realization. -/
def classification : Prop :=
  ∀ ν : ProbabilityMeasure Circle,
    ((∃ f : ShiftSpec.Phase, iid ν ∈ ShiftSpec.shiftLimitSet f.circleExtend) ↔
      ν = circleHaar ∨ ∃ r : ℕ+, ν = unityMarginal r) ∧
    ((ν = circleHaar ∨ ∃ r : ℕ+, ν = unityMarginal r) →
      ∃ f : ShiftSpec.Phase, ShiftSpec.IsFullShiftLimit f.circleExtend (iid ν))

end
end ComplexShiftLimits.IidPhaseSpec
