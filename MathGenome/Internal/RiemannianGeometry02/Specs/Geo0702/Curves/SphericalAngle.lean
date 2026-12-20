import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set
open scoped RealInnerProductSpace

namespace Geo0702.Curves.SphericalAngle.Spec

/-- The angle between the endpoints of a continuously differentiable unit-vector
curve on a closed interval is bounded by the integral of its speed. -/
def AngleLeIntegralSpeed : Prop :=
  ∀ (T : ℝ → EuclideanSpace ℝ (Fin 3)) (u v : ℝ), u ≤ v →
    ContDiffOn ℝ 1 T (Icc u v) →
    (∀ t ∈ Icc u v, ‖T t‖ = 1) →
    Real.arccos ⟪T u, T v⟫ ≤ (∫ t in u..v, ‖derivWithin T (Icc u v) t‖)

end Geo0702.Curves.SphericalAngle.Spec
