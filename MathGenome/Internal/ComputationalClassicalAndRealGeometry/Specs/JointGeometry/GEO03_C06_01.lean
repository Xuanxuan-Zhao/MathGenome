import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C06_01_Distance
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-! The ordinary-angle criterion and the full statement of GEO03-C06-01. -/

set_option linter.checkUnivs false

namespace JointGeometry.Specs.GEO03

/-- An affine equivalence preserves ordinary angles between nonzero rays
exactly when it scales all distances by a common positive factor. -/
def AnglePreservingIffSimilarity : Prop :=
  ∀ {V W P Q : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MetricSpace P] [NormedAddTorsor V P] [MetricSpace Q] [NormedAddTorsor W Q]
    {n : ℕ}, 0 < n → Module.finrank ℝ V = n → Module.finrank ℝ W = n →
    ∀ (f : P ≃ᵃ[ℝ] Q),
      (∀ x y z : P, x ≠ y → z ≠ y →
        EuclideanGeometry.angle (f x) (f y) (f z) = EuclideanGeometry.angle x y z) ↔
      ∃ s : ℝ, 0 < s ∧ ∀ x y : P, dist (f x) (f y) = s * dist x y

universe u₁ u₂ u₃ u₄

def EuclideanSimilarities : Prop :=
  DistanceScalingIff.{u₁, u₂, u₃, u₄} ∧
    DistanceScalingIffInCoordinates.{u₁, u₂, u₃, u₄} ∧
    BijectiveOfDistanceScaling.{u₁, u₂, u₃, u₄} ∧
    IsometryIffScaleEqOne.{u₁, u₂, u₃, u₄} ∧
    AnglePreservingIffSimilarity.{u₁, u₂, u₃, u₄}

end JointGeometry.Specs.GEO03
