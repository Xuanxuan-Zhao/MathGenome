import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Cusp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace Specs.YeChenExp.CuspFlux

open Set Filter Geometry

noncomputable section

abbrev logRadiusPoint_type := ℂ → ℝ → ℝ → ℂ

def logRadiusPoint : logRadiusPoint_type :=
  fun b t θ => b + Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)

abbrev cuspCircularMean_type := Set ℂ → ℂ → ℝ → ℝ

/-- The mean of the log density in the angular coordinate on a circle of radius `exp t`. -/
def cuspCircularMean : cuspCircularMean_type :=
  fun U b t => (∫ θ in (0 : ℝ)..2 * Real.pi,
    Real.log (hyperbolicDensity U (logRadiusPoint b t θ))) / (2 * Real.pi)

def cuspCircularMean_secondDerivative_type : Prop :=
  ∀ {Z : Set ℂ}, Z.Finite → (∃ p ∈ Z, ∃ q ∈ Z, p ≠ q) →
    ∀ (b : ℂ) (t : ℝ), (∀ θ ∈ Icc 0 (2 * Real.pi), logRadiusPoint b t θ ∈ Zᶜ) →
      ∃ a : ℝ, 0 < a ∧ HasDerivAt (deriv (cuspCircularMean Zᶜ b)) a t ∧
        a = (∫ θ in (0 : ℝ)..2 * Real.pi,
          Real.exp (2 * t) * hyperbolicDensity Zᶜ (logRadiusPoint b t θ) ^ 2) /
            (2 * Real.pi)

def cuspCircularMean_finite_end_type : Prop :=
  ∀ {Z : Set ℂ}, Z.Finite → (∃ p ∈ Z, ∃ q ∈ Z, p ≠ q) →
    ∀ p ∈ Z,
      (∃ C : ℝ, ∀ᶠ t in atBot, abs (cuspCircularMean Zᶜ p t + t + Real.log |t|) ≤ C) ∧
      Tendsto (deriv (cuspCircularMean Zᶜ p)) atBot (nhds (-1))

def cuspCircularMean_infinite_end_type : Prop :=
  ∀ {Z : Set ℂ}, Z.Finite → (∃ p ∈ Z, ∃ q ∈ Z, p ≠ q) →
    (∃ C : ℝ, ∀ᶠ t in atTop, abs (cuspCircularMean Zᶜ 0 t + t + Real.log |t|) ≤ C) ∧
    Tendsto (deriv (cuspCircularMean Zᶜ 0)) atTop (nhds (-1))

end

end Specs.YeChenExp.CuspFlux
