import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPeriodizedGreen
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Specs.YeChenExp.CDensityError

abbrev greenDensityError_type := ℝ → ℝ → ℝ × ℝ → ℝ≥0∞

/-- Positive part of the difference of the disk density and the density
obtained by summing over the lifts, in strip coordinates `(t, θ)`. The real
representatives at the pole can be ignored in the area integral. -/
def greenDensityError : greenDensityError_type := fun p u x =>
  ENNReal.ofReal
    (Green.planeGreen Base.unitDisk (Complex.exp (-(u : ℂ)))
          (Complex.exp (-(⟨x.1, x.2⟩ : ℂ))) ^ p / Real.sinh x.1 ^ 2 -
      (∑' j : ℤ, (CPeriodizedGreen.halfPlaneGreenTerm u x.1 x.2 j).toReal ^ p) / x.1 ^ 2)

/-- The integral of the positive part of the density difference on the
fundamental strip is uniformly of order `u ^ p` as the pole moves. -/
def greenDensityError_integral_type : Prop :=
  ∀ p : ℝ, 1 < p → p < 2 → ∃ C : ℝ, 0 < C ∧
    ∀ u : ℝ, 0 < u → u < 1 →
      (∫⁻ x in Ioi (0 : ℝ) ×ˢ Ioc (-Real.pi) Real.pi, greenDensityError p u x ∂volume)
        ≤ ENNReal.ofReal (C * u ^ p)

end Specs.YeChenExp.CDensityError
