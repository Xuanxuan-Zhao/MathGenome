import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.Geometry.Euclidean.Projection

namespace JointGeometry.Specs.GEO03

/-- Classification of Euclidean plane isometries. The origin and orientation are
arbitrary choices. The determinant is that of the linear part of the isometry.
An affine line is written as `AffineSubspace.mk' a U` with one-dimensional direction
`U`. The glide is the translation applied after reflection in that line. -/
def PlaneIsometryClassification : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [Fact (Module.finrank ℝ V = 2)]
    (orientation : Orientation ℝ V (Fin 2)) (o : P) (f : P → P), Isometry f →
    ∃ R : V ≃ₗᵢ[ℝ] V, (∀ x, f x = R (x -ᵥ o) +ᵥ f o) ∧
      ((LinearMap.det R.toLinearMap = 1 ∧
        ((∀ x, f x = x) ∨
          (∃ b : V, b ≠ 0 ∧ ∀ x, f x = b +ᵥ x) ∨
          (∃ c : P, ∃ θ : Real.Angle, θ ≠ 0 ∧
            (∀ x, f x = orientation.rotation θ (x -ᵥ c) +ᵥ c) ∧
            (∀ x, f x = x ↔ x = c)))) ∨
       (LinearMap.det R.toLinearMap = -1 ∧
        ∃ (a : P) (U : Submodule ℝ V), Module.finrank ℝ U = 1 ∧
          (((∀ x, f x = EuclideanGeometry.reflection (AffineSubspace.mk' a U) x) ∧
            (∀ x, f x = x ↔ x ∈ AffineSubspace.mk' a U)) ∨
            (∃ b : V, b ∈ U ∧ b ≠ 0 ∧
              (∀ x, f x = b +ᵥ EuclideanGeometry.reflection (AffineSubspace.mk' a U) x) ∧
              (∀ x, f x ≠ x)))))

end JointGeometry.Specs.GEO03
