import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.VectorRightInverse

noncomputable section

open MeasureTheory

namespace Specs.YeChenExp.VectorInvariance

open VectorRightInverse WeakData

def invariant_coefficient_periodic_type : Prop :=
  ∀ (param : Exp.Parameter) (ν : BoundedCoefficient),
    Field.InvariantCoefficient (Exp.f param) (ν : ℂ → ℂ) →
    (fun z => ν (z + normalizationMark)) =ᵐ[Base.planeArea] (ν : ℂ → ℂ)

/-- The normalized solution is periodic and its defect for the exponential map
is the constant obtained by evaluating the defect at zero. The constant extends
to a complex-linear functional on all bounded coefficients. -/
def normalized_vector_invariance_type : Prop :=
  ∀ (param : Exp.Parameter) (R : BoundedCoefficient →ₗ[ℂ] VectorCoordinates),
    IsVectorRightInverse R → (∀ ν, NormalizedVectorField (asVectorField (R ν))) →
    ∃ C : BoundedCoefficient →ₗ[ℂ] ℂ,
      (∀ ν, C ν = (R ν).1 param / (param : ℂ)) ∧
      ∀ ν : BoundedCoefficient, Field.InvariantCoefficient (Exp.f param) (ν : ℂ → ℂ) →
        Function.Periodic (R ν).1 normalizationMark ∧
        ∀ z : ℂ, (R ν).1 (Exp.f param z) = deriv (Exp.f param) z * (R ν).1 z + C ν * Exp.f param z

end Specs.YeChenExp.VectorInvariance
