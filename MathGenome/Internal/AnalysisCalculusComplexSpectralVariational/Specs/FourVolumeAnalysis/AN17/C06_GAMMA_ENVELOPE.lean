import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.GammaSelection

open Filter
open scoped Topology ENNReal

namespace Specs.FourVolumeAnalysis.AN17
universe u

def gammaLower_eq_iInf : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) (x : X),
    gammaLower F x = ⨅ s : ℕ → X, ⨅ _ : Tendsto s atTop (𝓝 x),
      liminf (fun j => F j (s j)) atTop

def gammaUpper_eq_iInf : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) (x : X),
    gammaUpper F x = ⨅ s : ℕ → X, ⨅ _ : Tendsto s atTop (𝓝 x),
      limsup (fun j => F j (s j)) atTop

def gammaEnvelopeProperties : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞),
    LowerSemicontinuous (gammaLower F) ∧ LowerSemicontinuous (gammaUpper F) ∧
      gammaLower F ≤ gammaUpper F

def gammaConverges_iff_envelopes : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) (G : X → ℝ≥0∞),
    GammaConverges F G ↔ gammaLower F = G ∧ G = gammaUpper F

def exists_gammaLimit_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞),
    (∃ G, GammaConverges F G) ↔ gammaLower F = gammaUpper F

def GammaConverges.unique : Prop :=
  ∀ {X : Type u} [MetricSpace X] {F : ℕ → X → ℝ≥0∞} {G H : X → ℝ≥0∞},
    GammaConverges F G → GammaConverges F H → G = H

end Specs.FourVolumeAnalysis.AN17
