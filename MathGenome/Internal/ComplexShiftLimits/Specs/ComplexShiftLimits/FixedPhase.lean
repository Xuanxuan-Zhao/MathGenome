import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ExactLimits
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseMarginals

open MeasureTheory

namespace ComplexShiftLimits.FixedPhaseSpec

open ShiftSpec ApproximationSpec PhaseModelSpec
open ShiftLimits.ProcessSpec (circleHaar)

/-- The exact positive-generator case of the fixed-function theorem, with the
original residue and position retained along a convergent centre. -/
def positiveGeneratorStatement : Prop :=
  ExactLimitsSpec.limitSetStatement ∧ ExactLimitsSpec.markedLimitStatement ∧
    ExactLimitsSpec.fullConvergenceStatement

/-- If the only exactly pretentious signed power is zero, every shift limit
has Haar marginals and common-rotation invariance and belongs to the Haar
or moving branch. Full convergence is possible only to the Haar word. -/
def zeroGeneratorStatement : Prop :=
  ∀ f : Phase, exactPowers f = {0} →
    (∀ X ∈ shiftLimitSet f.circleExtend,
      (∀ h : ℤ, X.map (fun x => x h) = circleHaar) ∧
      (∀ v : Circle, X.map (fun x h => v * x h) = X) ∧
      (X = phaseModelLaw .haar ∨
        ∃ r χ w d β ρ, IsAdmissiblePhaseModel (.moving r χ w d β ρ) ∧
          X = phaseModelLaw (.moving r χ w d β ρ))) ∧
    ∀ X, IsFullShiftLimit f.circleExtend X → X = phaseModelLaw .haar

end ComplexShiftLimits.FixedPhaseSpec
