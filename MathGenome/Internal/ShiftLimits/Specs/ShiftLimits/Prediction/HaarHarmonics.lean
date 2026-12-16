import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Process
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs

namespace ShiftLimits.HaarHarmonicsSpec

/-- For a fixed completely multiplicative circle-valued function, all ordinary
shift limits are iid Haar precisely when all positive powers satisfy (D). -/
def haarHarmonicsStatement : Prop :=
  ∀ f : Phase,
    (∀ μ : ProcessSpec.ProcessLaw Circle,
      ProcessSpec.IsOrdinaryShiftLimit f.circleExtend μ →
        μ = ProcessSpec.iid ProcessSpec.circleHaar) ↔
    ∀ k : ℕ, 0 < k → OrdinaryV89.D (f ^ (k : ℤ)).toArithmeticSequence

end ShiftLimits.HaarHarmonicsSpec
