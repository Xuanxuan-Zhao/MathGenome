import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData
import Mathlib.MeasureTheory.Function.LpSpace.Basic

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Specs.YeChenExp.VectorRightInverse

open WeakData

/-- Bounded measurable Beltrami coefficients, modulo equality almost everywhere.
The finite chart omits only the spherical null point at infinity. -/
abbrev BoundedCoefficient := Lp ℂ ∞ Base.planeArea

/-- Coordinates for a field, with the pointwise complex vector space operations. -/
abbrev VectorCoordinates := (ℂ → ℂ) × ℂ

def asVectorField (p : VectorCoordinates) : SphereVectorField := ⟨p.1, p.2⟩

/-- A compact-coordinate estimate with constants independent of the input coefficient. -/
def HasVectorModulus (R : BoundedCoefficient →ₗ[ℂ] VectorCoordinates) : Prop :=
  ∀ c : SphereChart, ∀ K : Set ℂ, IsCompact K →
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ (ν : BoundedCoefficient) (z w : ℂ), z ∈ K → w ∈ K →
        0 < dist z w → dist z w ≤ δ →
        ‖vectorInChart c (asVectorField (R ν)) z -
          vectorInChart c (asVectorField (R ν)) w‖ ≤
          C * ‖ν‖ * (dist z w * (1 + |Real.log (dist z w)|))

def IsVectorRightInverse (R : BoundedCoefficient →ₗ[ℂ] VectorCoordinates) : Prop :=
  (∀ ν : BoundedCoefficient,
    ContinuousSphereVectorField (asVectorField (R ν)) ∧
    SobolevSphereVectorField (asVectorField (R ν)) ∧
    VectorDbarEquation (asVectorField (R ν)) (ν : ℂ → ℂ)) ∧
  HasVectorModulus R

def vector_right_inverse_type : Prop :=
  ∃ R : BoundedCoefficient →ₗ[ℂ] VectorCoordinates, IsVectorRightInverse R

def normalized_vector_right_inverse_type : Prop :=
  ∃ R : BoundedCoefficient →ₗ[ℂ] VectorCoordinates,
    IsVectorRightInverse R ∧ ∀ ν, NormalizedVectorField (asVectorField (R ν))

/-- Uniqueness among continuous distributional solutions. -/
def normalized_vector_solution_unique_type : Prop :=
  ∀ (ν : SphereBeltramiCoefficient) (V W : SphereVectorField),
    ContinuousSphereVectorField V → ContinuousSphereVectorField W →
    VectorDbarEquation V ν → VectorDbarEquation W ν →
    NormalizedVectorField V → NormalizedVectorField W → V = W

end Specs.YeChenExp.VectorRightInverse
