import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.DirichletSums

/-! The maximal estimate of AN06-C01-12 on the probability period-one circle. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

noncomputable section

def maximalCirclePartialSum (f : AddCircle (1 : ℝ) → ℂ) (x : AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  ⨆ N : ℕ, ‖AN06.Fourier.DirichletSumsSpec.partialSum N f x‖ₑ

def MaximalCirclePartialSumType := type_of% maximalCirclePartialSum

/-- The ordinary symmetric Fourier sums satisfy a uniform strong maximal estimate. -/
def CircleMaximalBound : Prop :=
  ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
    ∀ f : AddCircle (1 : ℝ) → ℂ, MemLp f (ENNReal.ofReal p) AddCircle.haarAddCircle →
      Measurable (maximalCirclePartialSum f) ∧
      eLpNorm (maximalCirclePartialSum f) (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle

end

end Specs.FourierAN06.TimeFrequency
