import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.VectorInvariance
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.DenseOrbit

noncomputable section

open Set

namespace Specs.YeChenExp.VectorVanish

open VectorRightInverse WeakData

/-- A vector field with zero defect vanishes at a repelling fixed point
and at every finite preimage of that point. -/
def vector_vanish_backward_orbit_type : Prop :=
  ∀ (param : Exp.Parameter) (V : ℂ → ℂ) (p : ℂ),
    Exp.Repelling param 1 p →
    (∀ z : ℂ, V (Exp.f param z) = deriv (Exp.f param) z * V z) →
    V p = 0 ∧ EqOn V 0 (DenseOrbit.backwardOrbit param p)

/-- The normalized solution is periodic for each invariant coefficient.
Its exponential functional equation has a complex-linear defect, and
the kernel of that defect gives fields vanishing on the Julia set. -/
def normalized_vector_vanish_type : Prop :=
  ∀ (param : Exp.Parameter) (R : BoundedCoefficient →ₗ[ℂ] VectorCoordinates),
    IsVectorRightInverse R → (∀ ν, NormalizedVectorField (asVectorField (R ν))) →
    ∃ C : BoundedCoefficient →ₗ[ℂ] ℂ,
      (∀ ν, C ν = (R ν).1 param / (param : ℂ)) ∧
      ∀ ν : BoundedCoefficient,
        Field.InvariantCoefficient (Exp.f param) (ν : ℂ → ℂ) →
        Function.Periodic (R ν).1 normalizationMark ∧
        (∀ z : ℂ,
          (R ν).1 (Exp.f param z) =
            deriv (Exp.f param) z * (R ν).1 z + C ν * Exp.f param z) ∧
        (C ν = 0 → EqOn (R ν).1 0 (Julia.J param))

end Specs.YeChenExp.VectorVanish
