import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory

namespace Specs.AN06.Oscillation

/-- Uniform Lebesgue length bound for a derivative-controlled sublevel set.
The derivative is taken within the closed interval. Its lower bound is only
needed in the interior, so this formulation also covers a singleton interval. -/
def derivativeSublevelType : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b : ℝ) (g : ℝ → ℝ) (μ η : ℝ),
        ContDiffOn ℝ m g (Icc a b) →
        0 < μ → 0 ≤ η →
        (∀ t ∈ Ioo a b, μ ≤ |iteratedDerivWithin m g (Icc a b) t|) →
        volume.real {t ∈ Icc a b | |g t| ≤ η} ≤ C * (η / μ) ^ (1 / (m : ℝ))

end Specs.AN06.Oscillation
