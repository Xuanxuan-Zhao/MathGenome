import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.RelaxFormula

open Filter Topology

namespace Specs.FourVolumeAnalysis.AN17

universe u

def relaxationEnvelopeType : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : X → ENNReal),
    IsRelaxation F (ballRelaxation F) ∧
    (∀ x, ballRelaxation F x = ⨆ r : ℝ, ⨆ _ : 0 < r, ⨅ y ∈ Metric.ball x r, F y) ∧
    (∀ x, ballRelaxation F x =
      ⨅ s : ℕ → X, ⨅ _ : Tendsto s atTop (𝓝 x), liminf (fun j => F (s j)) atTop) ∧
    (∀ x, ∃ s : ℕ → X, Tendsto s atTop (𝓝 x) ∧
      Tendsto (fun j => F (s j)) atTop (𝓝 (ballRelaxation F x))) ∧
    (⨅ x, ballRelaxation F x) = (⨅ x, F x) ∧
    ∀ K : ENNReal → Set X,
      (∀ t < ⊤, IsCompact (K t) ∧ {x | F x ≤ t} ⊆ K t) →
      (∀ t < ⊤, {x | ballRelaxation F x ≤ t} ⊆ K (t + 1)) ∧
      ((⨅ x, F x) < ⊤ → ∃ x, (∀ y, ballRelaxation F x ≤ ballRelaxation F y) ∧
        ballRelaxation F x = ⨅ y, F y)

end Specs.FourVolumeAnalysis.AN17
