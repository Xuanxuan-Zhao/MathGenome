import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Approximation
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerIndex

open Filter
open scoped Topology

namespace ComplexShiftLimits.ExactLimitsSpec

open ShiftSpec ResidueSpec ApproximationSpec PhaseModelSpec PowerIndexSpec

/-- For a positive generator of the exact powers, the shift limits have that
root order and range over all cluster points of the corresponding centre. -/
def limitSetStatement : Prop :=
  ∀ (f : Phase) (e : Positive) (χ : ModelCharacter) (w : Phase) (t : ℝ),
    exactPowers f = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) →
    IsExactPretence (f ^ (e : ℕ)) χ w t →
    shiftLimitSet f.circleExtend =
      (fun η => phaseModelLaw (.fixed e χ w t η)) '' cutoffClusterSet (fixedPhaseCentre w t) ∧
    ∀ X ∈ shiftLimitSet f.circleExtend, powerIndex X = (e : ℕ)

/-- Convergence of the centre along any divergent cutoffs gives convergence
of the original observations together with their actual sampling marks. -/
def markedLimitStatement : Prop :=
  ∀ (f : Phase) (e : Positive) (χ : ModelCharacter) (w : Phase) (t : ℝ),
    exactPowers f = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) →
    IsExactPretence (f ^ (e : ℕ)) χ w t →
    ∀ (N : ℕ → Positive) (η : Circle),
      Tendsto (fun j => (N j : ℕ)) atTop atTop →
      Tendsto (fun j => fixedPhaseCentre w t (N j)) atTop (𝓝 η) →
      IsMarkedShiftLimitAlong (fun _ => f.circleExtend) N
        (phaseModelMarkedLaw (.fixed e χ w t η))

/-- Full ordinary convergence in the positive-generator case. -/
def fullConvergenceStatement : Prop :=
  ∀ (f : Phase) (e : Positive) (χ : ModelCharacter) (w : Phase) (t : ℝ),
    exactPowers f = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) →
    IsExactPretence (f ^ (e : ℕ)) χ w t →
    ((∃ X, IsFullShiftLimit f.circleExtend X) ↔
            t = 0 ∧ ∃ c : Circle, Tendsto (centreRotation w) atTop (𝓝 c))

end ComplexShiftLimits.ExactLimitsSpec
