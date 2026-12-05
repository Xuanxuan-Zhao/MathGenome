import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Geometry

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

def CubeType := ℕ → Type

/-- The positive real parameter is the side length. -/
def CubeValue : CubeType :=
  fun d => Point d × {ℓ : ℝ // 0 < ℓ}

def CubeSetType := ∀ {d : ℕ}, CubeValue d → Set (Point d)

def cubeSetValue : CubeSetType :=
  fun Q => {x | ∀ i, |x i - Q.1 i| ≤ (Q.2 : ℝ) / 2}

def AverageType :=
  ∀ {d : ℕ}, (Point d → ℂ) → CubeValue d → ℂ

noncomputable def averageValue : AverageType :=
  fun f Q =>
    (volume (cubeSetValue Q)).toReal⁻¹ • ∫ x in cubeSetValue Q, f x

def AbsAverageType :=
  ∀ {d : ℕ}, (Point d → ℂ) → CubeValue d → ℝ≥0∞

noncomputable def absAverageValue : AbsAverageType :=
  fun f Q =>
    (∫⁻ x in cubeSetValue Q, ‖f x‖ₑ) / volume (cubeSetValue Q)

def CubeMaximalType :=
  ∀ {d : ℕ}, (Point d → ℂ) → Point d → ℝ≥0∞

noncomputable def cubeMaximalValue : CubeMaximalType :=
  fun f x => ⨆ Q, ⨆ (_ : x ∈ cubeSetValue Q), absAverageValue f Q

end Specs.AN06.Geometry
