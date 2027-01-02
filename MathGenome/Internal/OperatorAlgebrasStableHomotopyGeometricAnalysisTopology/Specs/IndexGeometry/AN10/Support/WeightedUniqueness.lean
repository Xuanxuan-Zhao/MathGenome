import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Real

namespace Specs.IndexGeometry.AN10

def weightedUniqueness : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f : ℝ → H), Continuous f → (∃ C : ℝ, ∀ t, ‖f t‖ ≤ C) →
    (∀ θ : ℝ, |θ| < π →
      (∫ t : ℝ, (Real.exp (-θ * t) / (2 * Real.cosh (π * t))) • f t) = 0) →
    ∀ t, f t = 0

end Specs.IndexGeometry.AN10
