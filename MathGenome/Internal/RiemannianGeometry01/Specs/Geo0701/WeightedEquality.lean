import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter MeasureTheory Set
open scoped Topology

namespace Geo0701.Specs

/-- The weighted-mean equality step in C05.03, using real representatives of
the functions on the given intervals. -/
def weightedMeanEqualityType : Prop :=
  ∀ (a w : ℝ → ℝ) (r R : ℝ),
    0 < r → r < R →
    Measurable ((Ioo 0 R).domRestrict a) →
    (∀ t ∈ Ioo 0 R, a t ∈ Icc 0 1) →
    AntitoneOn a (Ioo 0 R) →
    Tendsto a (𝓝[Ioo 0 R] 0) (𝓝 1) →
    ContinuousOn w (Icc 0 R) →
    (∀ t ∈ Ioo 0 R, 0 < w t) →
    (∫ t in (0 : ℝ)..r, a t * w t) / (∫ t in (0 : ℝ)..r, w t) =
      (∫ t in (0 : ℝ)..R, a t * w t) / (∫ t in (0 : ℝ)..R, w t) →
    (∫ t in (0 : ℝ)..r, a t * w t) / (∫ t in (0 : ℝ)..r, w t) = 1 ∧
      (∫ t in (0 : ℝ)..R, a t * w t) / (∫ t in (0 : ℝ)..R, w t) = 1

end Geo0701.Specs
