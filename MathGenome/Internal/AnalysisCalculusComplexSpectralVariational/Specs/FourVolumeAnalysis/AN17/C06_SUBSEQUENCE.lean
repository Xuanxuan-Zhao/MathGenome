import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_GAMMA_DEF

open scoped ENNReal

namespace Specs.FourVolumeAnalysis.AN17
universe u

def gammaConverges_iff_subsequence : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) (G : X → ℝ≥0∞),
    GammaConverges F G ↔ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ GammaConverges (F ∘ φ ∘ ψ) G

end Specs.FourVolumeAnalysis.AN17
