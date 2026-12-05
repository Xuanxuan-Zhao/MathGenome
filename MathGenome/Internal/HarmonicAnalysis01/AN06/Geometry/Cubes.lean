import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory
open scoped ENNReal

namespace AN06.Geometry

/-- An axis-parallel cube specified by its center and positive full side length. -/
abbrev Cube (d : ℕ) := EuclideanSpace ℝ (Fin d) × {ℓ : ℝ // 0 < ℓ}

variable {d : ℕ}

/-- The closed set of points of the cube. -/
def cubeSet (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, |x i - Q.1 i| ≤ (Q.2 : ℝ) / 2}

/-- The Lebesgue average of a complex-valued function on a cube. -/
noncomputable def average (f : EuclideanSpace ℝ (Fin d) → ℂ) (Q : Cube d) : ℂ :=
  (volume (cubeSet Q)).toReal⁻¹ • ∫ x in cubeSet Q, f x

/-- The Lebesgue average of the modulus, with values in the extended nonnegative reals. -/
noncomputable def absAverage (f : EuclideanSpace ℝ (Fin d) → ℂ) (Q : Cube d) : ℝ≥0∞ :=
  (∫⁻ x in cubeSet Q, ‖f x‖ₑ) / volume (cubeSet Q)

/-- The supremum of the averages of the modulus over all cubes containing the point. -/
noncomputable def cubeMaximal (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ (Q : Cube d), ⨆ (_ : x ∈ cubeSet Q), absAverage f Q

end AN06.Geometry
