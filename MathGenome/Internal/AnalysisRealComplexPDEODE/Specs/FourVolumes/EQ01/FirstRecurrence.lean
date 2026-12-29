import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Series

open FourVolumes.EQ01.Series.Spec
namespace FourVolumes.EQ01.FirstRecurrence.Spec

/-- Ordinary formal solution with analytic spatial slices. Uniqueness holds
even among all formal solutions, without any convergence condition. -/
def recurrenceType : Prop :=
  ∀ {d N : ℕ} (G : FirstRhs d N ℝ), AnalyticAt ℝ G 0 →
    ∃ V, FirstFormal 0 G 0 V ∧ AnalyticSlices 0 V ∧
      ∀ W, FirstFormal 0 G 0 W → W = V

/-- Holomorphic right sides and complex formal competitors. -/
def complexRecurrenceType : Prop :=
  ∀ {d N : ℕ} (G : FirstRhs d N ℂ), AnalyticAt ℂ G 0 →
    ∃ V, FirstFormal 0 G 0 V ∧ AnalyticSlices 0 V ∧
      ∀ W, FirstFormal 0 G 0 W → W = V

end FourVolumes.EQ01.FirstRecurrence.Spec
