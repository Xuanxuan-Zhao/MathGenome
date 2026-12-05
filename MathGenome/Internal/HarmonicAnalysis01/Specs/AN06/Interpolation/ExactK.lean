import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Rearrangement
import Mathlib.Analysis.Normed.Module.Basic

/-! The exact (L^1,L^\infty) formula in AN06, Proposition 1.10. -/

open MeasureTheory Set
open scoped ENNReal

namespace AN06.Interpolation.ExactKSpec

open RearrangementSpec

/-- On the algebraic sum of (L^1) and (L^\infty), the (K)-functional
at a positive scale is the integral of the decreasing rearrangement up to that scale. -/
def LebesgueKOneTopEqLintegralRearrangement : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {f : X → E} {t : ℝ},
    memLebesgueSumValue μ 1 ∞ f → 0 < t →
    lebesgueKValue μ 1 ∞ f t =
      ∫⁻ s in Ioo (0 : ℝ) t, rearrangementValue μ f s ∂volume

end AN06.Interpolation.ExactKSpec
