import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.GammaBounds

open Filter
open scoped Topology ENNReal

namespace Specs.FourVolumeAnalysis.AN17
universe u

def gammaLower_attained : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) (x : X),
    ∃ s : ℕ → X, Tendsto s atTop (𝓝 x) ∧
      liminf (fun j => F j (s j)) atTop = gammaLower F x

def gammaUpper_attained : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) (x : X),
    ∃ s : ℕ → X, Tendsto s atTop (𝓝 x) ∧
      limsup (fun j => F j (s j)) atTop = gammaUpper F x

end Specs.FourVolumeAnalysis.AN17
