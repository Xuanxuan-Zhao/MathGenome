import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Specs.YeChenExp.CWeightedDef

abbrev ell_type := ℝ → ℝ

/-- The Green-height to hyperbolic-distance function on positive heights. -/
def ell : ell_type :=
  fun h => Real.log (Real.cosh (h / 2) / Real.sinh (h / 2))

abbrev greenWeightedDensity_type := Set ℂ → ℂ → ℝ → ℂ → ℝ≥0∞

/-- On a proper simply connected domain, the weight uses the positive finite
Green height away from the pole and the curvature −1 hyperbolic density. -/
def greenWeightedDensity : greenWeightedDensity_type :=
  fun U x p =>
    (U \ {x}).indicator fun z =>
      ENNReal.ofReal (Real.rpow (Geometry.green U x z).toReal p *
        Geometry.hyperbolicDensity U z ^ 2)

abbrev greenWeightedArea_type := Set ℂ → ℂ → ℝ → Measure ℂ

/-- Green-weighted hyperbolic area, defined for every real exponent. -/
def greenWeightedArea : greenWeightedArea_type :=
  fun U x p => Base.planeArea.withDensity (greenWeightedDensity U x p)

def greenWeightedArea_apply_type : Prop :=
  ∀ (U : Set ℂ) (x : ℂ) (p : ℝ) (s : Set ℂ), IsOpen U →
    greenWeightedArea U x p s =
      ∫⁻ z in s ∩ (U \ {x}),
        ENNReal.ofReal (Real.rpow (Geometry.green U x z).toReal p *
          Geometry.hyperbolicDensity U z ^ 2) ∂Base.planeArea

def greenWeightedArea_pole_type : Prop :=
  ∀ (U : Set ℂ) (x : ℂ) (p : ℝ), greenWeightedArea U x p {x} = 0

end Specs.YeChenExp.CWeightedDef
