import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Affine
import Mathlib.Geometry.Euclidean.Projection

/-! Nearest points and attained distances between Euclidean affine flats. -/

namespace JointGeometry.Specs.GEO03

def TranslatedFlatProjectionUniqueNearest : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (a X : P) (U : Submodule ℝ V),
    let p := U.starProjection (X -ᵥ a) +ᵥ a
    p ∈ translatedFlat ℝ a U ∧
      ∀ y ∈ translatedFlat ℝ a U, dist X p ≤ dist X y ∧
        (dist X p = dist X y ↔ y = p)

def TranslatedFlatsSquaredDistance : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (a b : P) (U W : Submodule ℝ V),
    let d := ‖(b -ᵥ a) - (U ⊔ W).starProjection (b -ᵥ a)‖ ^ 2
    (∃ x ∈ translatedFlat ℝ a U, ∃ y ∈ translatedFlat ℝ b W, dist x y ^ 2 = d) ∧
      ∀ x ∈ translatedFlat ℝ a U, ∀ y ∈ translatedFlat ℝ b W, d ≤ dist x y ^ 2

end JointGeometry.Specs.GEO03
