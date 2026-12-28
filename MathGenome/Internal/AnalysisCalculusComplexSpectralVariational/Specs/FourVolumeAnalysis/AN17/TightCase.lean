import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ConcentrationFunction

open MeasureTheory Filter Topology

namespace Specs.FourVolumeAnalysis.AN17

/-- The full-mass alternative on the already relabeled sequence. -/
def tightCaseType : Prop :=
  ∀ {d : ℕ} (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (μ j)]
    (m : ℝ) (Q : ℕ → ℝ), 0 < m → (∀ j, (μ j).real Set.univ = m) →
    (∀ k : ℕ, 0 < k → Tendsto (fun j => concentration (μ j) (k : ℝ)) atTop (𝓝 (Q k))) →
    Tendsto Q atTop (𝓝 m) → tight μ m

end Specs.FourVolumeAnalysis.AN17
