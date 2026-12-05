import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Independent statements for AN06-C01-11. -/

open MeasureTheory Set
open scoped ENNReal FourierTransform

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

noncomputable section

/-- Inverse Euclidean Fourier integration over the frequencies strictly below the cutoff. -/
def halfLineProjection (f : SchwartzMap ℝ ℂ) (u x : ℝ) : ℂ :=
  ∫ η in Iio u, Real.fourierChar (η * x) • 𝓕 (f : ℝ → ℂ) η

/-- The pointwise supremum of the absolute half-line projections over real cutoffs. -/
def maximalHalfLineProjection (f : SchwartzMap ℝ ℂ) (x : ℝ) : ℝ :=
  ⨆ u : ℝ, ‖halfLineProjection f u x‖

def HalfLineProjectionType := type_of% halfLineProjection
def MaximalHalfLineProjectionType := type_of% maximalHalfLineProjection

/-- Measurability and the uniform strong `L^p` estimate for the real-line maximal projection. -/
def HalfLineProjectionBound : Prop :=
  ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
    ∀ f : SchwartzMap ℝ ℂ,
      Measurable (maximalHalfLineProjection f) ∧
      MemLp (maximalHalfLineProjection f) (ENNReal.ofReal p) volume ∧
      eLpNorm (maximalHalfLineProjection f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) volume

end

end Specs.FourierAN06.TimeFrequency
