import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MinimumBounds

open Filter
open scoped ENNReal Topology

namespace Specs.FourVolumeAnalysis.AN17
universe u

def fundamentalMinima : Prop :=
  ∀ {X : Type u} [MetricSpace X] {F : ℕ → X → ℝ≥0∞} {G : X → ℝ≥0∞},
    GammaConverges F G → (⨅ x, G x) < ∞ → Equicoercive F →
    (∃ x, G x = ⨅ y, G y) ∧
    Tendsto (fun j => ⨅ y, F j y) atTop (𝓝 (⨅ y, G y)) ∧
    (∀ᶠ j in atTop, (⨅ y, F j y) < ∞) ∧
    (∀ (s : ℕ → X) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) →
      (∀ᶠ j in atTop, F j (s j) ≤ (⨅ y, F j y) + ENNReal.ofReal (e j)) →
      (∃ K : Set X, IsCompact K ∧ ∀ᶠ j in atTop, s j ∈ K) ∧
      ∀ x, MapClusterPt x atTop s → G x = ⨅ y, G y) ∧
    (∀ x, G x = (⨅ y, G y) → ∃ s, IsRecovery F G x s ∧
      (∀ᶠ j in atTop, F j (s j) < ∞) ∧
      Tendsto (fun j => (F j (s j)).toReal - (⨅ y, F j y).toReal) atTop (𝓝 0))

end Specs.FourVolumeAnalysis.AN17
