import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic

namespace OrdinaryV89.ApPrimitiveSpec

/-- Vanishing of the oriented boundary integral of a filled triangle in a holomorphic domain. -/
def triangleIntegralZero : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {a b c : ℂ},
    IsOpen U → DifferentiableOn ℂ f U → convexHull ℝ {a, b, c} ⊆ U →
    let ω := fun z ↦ (1 : ℂ →L[ℂ] ℂ).smulRight (f z)
    curveIntegral ω (Path.segment a b) +
      curveIntegral ω (Path.segment b c) +
      curveIntegral ω (Path.segment c a) = 0

/-- A holomorphic function has a complex primitive on each open disk in its domain. -/
def primitiveOnBall : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {c : ℂ} {r : ℝ},
    IsOpen U → DifferentiableOn ℂ f U → Metric.ball c r ⊆ U →
    Complex.IsExactOn f (Metric.ball c r)

end OrdinaryV89.ApPrimitiveSpec
