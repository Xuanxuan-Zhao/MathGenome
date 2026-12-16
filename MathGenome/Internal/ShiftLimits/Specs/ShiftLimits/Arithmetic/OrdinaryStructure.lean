import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Structure

namespace ShiftLimits.OrdinaryStructureSpec

/-- Every ordinary shift limit of a fixed completely multiplicative circle
phase is the law of a stationary zero-entropy background multiplied
coordinatewise by independent iid circle noise. -/
def statement : Prop :=
  ∀ (f : Phase) (X : ProcessSpec.ProcessLaw Circle),
    ProcessSpec.IsOrdinaryShiftLimit f.circleExtend X →
    StructureSpec.HasNoiseRepresentation X

end ShiftLimits.OrdinaryStructureSpec
