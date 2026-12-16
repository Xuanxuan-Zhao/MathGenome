import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Structure
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs

open MeasureTheory

namespace ShiftLimits.HarmonicDistanceSpec

/-- Conditions (i) and (ii) of Corollary 3.2, on the coordinate realization
of each ordinary shift limit. -/
def harmonicDistanceStatement : Prop :=
  ∀ (f : Phase) (a : ℤ), a ≠ 0 →
    (OrdinaryV89.D (f ^ a).toArithmeticSequence ↔
      ∀ μ : ProcessSpec.ProcessLaw Circle,
        ProcessSpec.IsOrdinaryShiftLimit f.circleExtend μ →
        StructureSpec.siteConditionalExpectation (μ : Measure (ProcessSpec.Path Circle))
          {i | i ≠ 0} id 0 (fun z : Circle ↦ (z : ℂ) ^ a)
          =ᵐ[(μ : Measure (ProcessSpec.Path Circle))] 0)

end ShiftLimits.HarmonicDistanceSpec
