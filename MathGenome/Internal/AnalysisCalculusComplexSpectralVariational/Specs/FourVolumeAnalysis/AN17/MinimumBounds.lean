import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Equicoercive
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_GAMMA_DEF

open Filter
open scoped Topology ENNReal

namespace Specs.FourVolumeAnalysis.AN17
universe u

def minimumBounds : Prop :=
  ∀ {X : Type u} [MetricSpace X] {F : ℕ → X → ℝ≥0∞} {G : X → ℝ≥0∞},
    GammaConverges F G → (⨅ x, G x) < ∞ → Equicoercive F →
      (∃ x, G x = ⨅ y, G y) ∧
      Tendsto (fun j => ⨅ x, F j x) atTop (𝓝 (⨅ x, G x))

end Specs.FourVolumeAnalysis.AN17
