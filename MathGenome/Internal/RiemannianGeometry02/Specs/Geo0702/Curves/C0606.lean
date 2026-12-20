import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SpaceCurveData
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set
open scoped ContDiff

namespace Geo0702.Curves.C0606.Spec

open _root_.Specs.Geo0701.SpaceCurveData

/-- The normalized velocity of a regular space curve, in the Euclidean norm. -/
noncomputable def unitTangent (γ : ℝ → Vec3) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (speed univ γ t)⁻¹ • WithLp.toLp 2 (deriv γ t)

/-- The norm of the derivative of the unit tangent with respect to increasing
arc length. In the original parameter the chain rule divides by `ds/dt`. -/
noncomputable def absoluteCurvature (γ : ℝ → Vec3) (t : ℝ) : ℝ :=
  ‖deriv (unitTangent γ) t‖ / deriv (arcCoordinate univ γ 0) t

/-- Fenchel's bound on every full period of a smooth regular closed space
curve. Total absolute curvature is the length of the unit tangent curve. -/
def FenchelTotalCurvatureBound : Prop :=
  ∀ (γ : ℝ → Vec3) (a P : ℝ), 0 < P →
    Function.Periodic γ P → ContDiff ℝ ∞ γ → IsRegularOn univ γ →
    let total := ∫ t in a..a + P, absoluteCurvature γ t * speed univ γ t
    total = (∫ t in a..a + P, ‖deriv (unitTangent γ) t‖) ∧ 2 * Real.pi ≤ total

end Geo0702.Curves.C0606.Spec
