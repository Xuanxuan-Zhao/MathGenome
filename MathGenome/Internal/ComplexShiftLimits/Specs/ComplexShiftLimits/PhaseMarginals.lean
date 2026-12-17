import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerIndex

open MeasureTheory

namespace ComplexShiftLimits.PhaseMarginalsSpec

open PhaseModelSpec
open ShiftLimits.ProcessSpec (circleHaar)

noncomputable section

def phaseModelPowerIndexStatement : Prop :=
  ∀ a : PhaseModelData, IsAdmissiblePhaseModel a →
    PowerIndexSpec.powerIndex (phaseModelLaw a) = phaseModelRootOrder a

def phaseModelOneSiteHaarStatement : Prop :=
  ∀ a : PhaseModelData, IsAdmissiblePhaseModel a → ∀ h : ℤ,
    (phaseModelLaw a).map (fun x => x h) = circleHaar ↔
      match a with
      | .fixed .. => False
      | _ => True

def haarPhaseRotationStatement : Prop :=
  ∀ v : Circle, (phaseModelLaw .haar).map (fun x h => v * x h) = phaseModelLaw .haar

def movingPhaseRotationStatement : Prop :=
  ∀ (r : ShiftSpec.Positive) (χ : ResidueSpec.ModelCharacter) (w : ShiftSpec.Phase)
    (d : ShiftSpec.Positive) (β : ℝ) (ρ : ProbabilityMeasure Circle) (v : Circle),
    (phaseModelLaw (.moving r χ w d β ρ)).map (fun x h => v * x h) =
      phaseModelLaw (.moving r χ w d β ρ)

end
end ComplexShiftLimits.PhaseMarginalsSpec
