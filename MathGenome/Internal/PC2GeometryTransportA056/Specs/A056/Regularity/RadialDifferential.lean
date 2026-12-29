import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MassRatioData
import Mathlib.Analysis.BoundedVariation

noncomputable section
open MeasureTheory Set
namespace A056.Varifold
variable {N m : ℕ} {U : Set (E N)}

/-- The scalar moment of a local representative on an open ball. -/
def radialMoment (lam : LocalVectorMeasure U (E N)) (W : RCOpen U)
    (a : E N) (t : ℝ) : ℝ :=
  ∫ᵛ x, {y : U | ‖y.val - a‖ < t}.indicator (fun y => y.val - a) x ∂[innerSL ℝ; lam.val W]

/-- Density of the radial defect before pushforward. At the center it is zero. -/
def radialDefect (a : E N) (z : GrassmannBundle U m) : ℝ :=
  ‖perpProj z.2 (z.1.val - a)‖ ^ 2 / ‖z.1.val - a‖ ^ 2

namespace RadialDifferentialSpec

def regularity : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (a : E N) (R : ℝ),
  V.admissibleRadius a R →
  LocallyBoundedVariationOn (fun t => (V.massRatio a t).toReal) (Ioo 0 R) ∧
  ∀ t ∈ Ioo 0 R, ContinuousWithinAt (fun r => (V.massRatio a r).toReal) (Iio t) t

/-- Test the distributional derivative. The Q integral is written by pullback
along the radius, with zero contribution at radius zero. -/
def differential : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (a : E N) (R : ℝ),
  V.admissibleRadius a R →
  ∀ lam : LocalVectorMeasure U (E N), V.HasNegativeFirstVariation lam →
  ∀ W : RCOpen U, {x : U | ‖x.val - a‖ < R} ⊆ W.val →
  ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 R →
  -(∫ t in Ioo 0 R, deriv ψ t * (V.massRatio a t).toReal) =
    (∫ z, ψ ‖z.1.val - a‖ / ‖z.1.val - a‖ ^ m * radialDefect a z ∂V.val) +
    ∫ t in Ioo 0 R, ψ t / t ^ (m+1) * radialMoment lam W a t

end RadialDifferentialSpec
end A056.Varifold
