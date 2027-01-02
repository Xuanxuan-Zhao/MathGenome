import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory Filter Real Set
open scoped Topology NNReal

namespace IndexGeometry.GEO12

/-- C03.06. The half-line is represented by the nonnegative reals.
Both asymptotic equivalences are expressed as limits of ratios. -/
def LaplaceTauberianStatement : Prop :=
  ∀ (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] (A α : ℝ), 0 < A → 0 < α →
    (∀ t : ℝ, 0 < t → Integrable (fun x : ℝ≥0 => exp (-t * (x : ℝ))) μ) →
    Tendsto (fun t : ℝ => (∫ x : ℝ≥0, exp (-t * (x : ℝ)) ∂μ) / (A * t ^ (-α)))
      (𝓝[>] 0) (𝓝 1) →
    Tendsto (fun R : ℝ => μ.real {x : ℝ≥0 | (x : ℝ) ≤ R} /
      (A * R ^ α / Gamma (α + 1))) atTop (𝓝 1)

end IndexGeometry.GEO12
