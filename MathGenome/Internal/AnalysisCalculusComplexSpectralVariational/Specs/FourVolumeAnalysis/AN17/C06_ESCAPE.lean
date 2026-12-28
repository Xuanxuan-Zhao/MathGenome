import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_GAMMA_DEF

open Filter
open scoped Topology ENNReal

namespace Specs.FourVolumeAnalysis.AN17

noncomputable def movingWell (j : ℕ) (x : ℝ) : ℝ≥0∞ :=
  if x = (j : ℝ) then 0 else 1

def movingWellExample : Prop :=
  (∀ (x : ℝ) (s : ℕ → ℝ), Tendsto s atTop (𝓝 x) →
    ∀ᶠ j in atTop, movingWell j (s j) = 1) ∧
  GammaConverges movingWell (fun _ => 1) ∧
  (∀ j, (⨅ x : ℝ, movingWell j x) = 0) ∧
  (∀ j (x : ℝ), movingWell j x = (⨅ y : ℝ, movingWell j y) ↔ x = (j : ℝ)) ∧
  (∀ s : ℕ → ℝ, (∀ j, movingWell j (s j) = ⨅ x : ℝ, movingWell j x) →
    ∀ K : Set ℝ, IsCompact K → ∀ᶠ j in atTop, s j ∉ K)

end Specs.FourVolumeAnalysis.AN17
