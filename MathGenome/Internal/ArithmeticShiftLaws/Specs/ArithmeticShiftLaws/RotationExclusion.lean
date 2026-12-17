import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.IrrationalComponents
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.NecessityD

open Filter
open ArithmeticShiftLaws.APhaseEstimatesSpec (PhaseInverseEstimate PhaseResidualFactorization)
open ArithmeticShiftLaws.IrrationalComponentsSpec (InfiniteOrder rotationLaw)
open ArithmeticShiftLaws.ShiftLawSpec

namespace ArithmeticShiftLaws.RotationExclusionSpec

/-- Under (I) and (L), no tight scalar row satisfying the phase approximation
tests has the complex-valued observation of an irrational rotation as an
ordinary subsequential shift limit. -/
def exclusionStatement : Prop :=
  PhaseInverseEstimate → PhaseResidualFactorization →
  ∀ (a : Circle), InfiniteOrder a →
  ∀ (d : ℂ) (X : ℕ → ℕ → ℂ) (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop),
    PhaseClassSpec.InPhaseApproximationClass (fun j => (N j : ℕ))
      ⟨fun j => (N j).pos, hN⟩ X →
    ¬ IsOrdinaryShiftLimit d X N ((rotationLaw a).map (fun x h => (x h : ℂ)))

end ArithmeticShiftLaws.RotationExclusionSpec
