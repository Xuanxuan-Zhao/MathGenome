import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_GAMMA_DEF

open TopologicalSpace
open scoped ENNReal

namespace Specs.FourVolumeAnalysis.AN17
universe u

def gammaSubsequenceCompactness : Prop :=
  ∀ {X : Type u} [MetricSpace X] [SeparableSpace X] (F : ℕ → X → ℝ≥0∞),
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : X → ℝ≥0∞, GammaConverges (F ∘ φ) G

end Specs.FourVolumeAnalysis.AN17
