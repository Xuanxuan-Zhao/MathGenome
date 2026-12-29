import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TimeDerivative

open MeasureTheory Filter
open scoped Topology ContDiff
namespace FourVolumes.EQ01.Time

/-- Simultaneous approximation of the path and its distributional time derivative.
The embedding may be any continuous real linear map. -/
def timeSmoothing : Prop :=
  ∀ (T : {t : ℝ // 0 < t}) {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (i : X →L[ℝ] Y) (u : ℝ → X) (g : ℝ → Y),
    MemLp u 2 (timeMeasure T) → MemLp g 2 (timeMeasure T) →
    HasTimeDeriv T (i ∘ u) g →
    ∃ v : ℕ → ℝ → X, (∀ n, ContDiff ℝ ∞ (v n)) ∧
      Tendsto (fun n => eLpNorm (v n - u) 2 (timeMeasure T)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (i ∘ deriv (v n) - g) 2 (timeMeasure T)) atTop (𝓝 0)

end FourVolumes.EQ01.Time
