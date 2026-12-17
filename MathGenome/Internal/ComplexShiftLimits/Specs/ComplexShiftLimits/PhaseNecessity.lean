import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrimeExtraction
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerIndex

open Filter
open scoped Topology

namespace ComplexShiftLimits.PhaseNecessitySpec

open ShiftSpec ResidueSpec ApproximationSpec PolynomialSpec PhaseModelSpec PowerIndexSpec

/-- Necessity for a single fixed phase, with the original sampling marks retained
on a further subsequence. The two positive-index alternatives retain the
arithmetic information about the powered function. -/
def necessity : Prop :=
  ∀ (f : Phase) (N : ℕ → Positive) (X : ProcessLaw Circle),
    IsShiftLimitAlong (fun _ => f.circleExtend) N X →
    ∃ (σ : ℕ → ℕ) (a : PhaseModelData),
      StrictMono σ ∧ phaseModelRootOrder a = powerIndex X ∧
      IsAdmissiblePhaseModel a ∧ X = phaseModelLaw a ∧
      IsMarkedShiftLimitAlong (fun _ => f.circleExtend) (N ∘ σ) (phaseModelMarkedLaw a) ∧
      match a with
      | .haar => True
      | .fixed r χ w t η =>
          IsExactPretence (f ^ (r : ℕ)) χ w t ∧
          Tendsto (fun j => fixedPhaseCentre w t (N (σ j))) atTop (𝓝 η)
      | .moving r χ w d β _ =>
          ∃ t : ℕ → ℝ,
            IsFixedCharacterApproximation (f ^ (r : ℕ)) (N ∘ σ) χ t ∧
            HasPolynomialScale d β (N ∘ σ) t ∧
            (∀ p : Nat.Primes, Tendsto
              (fun j => (f ^ (r : ℕ)) p.val / (characterStar χ p.val * twist (t j) p.val))
              atTop (𝓝 (w p.val))) ∧
            ShiftLimits.Phase.RowConditions (fun j => (N (σ j) : ℕ))
              (movingResidual (f ^ (r : ℕ)) χ w t)

end ComplexShiftLimits.PhaseNecessitySpec
