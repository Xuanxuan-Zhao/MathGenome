import Mathlib.MeasureTheory.Measure.FiniteMeasure

open MeasureTheory Filter Topology
open scoped NNReal

namespace FourVolumeAnalysis.AN17

/-- Weak convergence on the compactum, with ambient mass conclusions. -/
def CompactMeasureLimit {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (K : Set E) (u : ℕ → FiniteMeasure E) (μ : FiniteMeasure E) : Prop :=
  μ Kᶜ = 0 ∧
  (∀ g : C(K, ℝ),
    Tendsto (fun j => ∫ x, g x ∂((u j).comap (Subtype.val : K → E) : Measure K))
      atTop (𝓝 (∫ x, g x ∂(μ.comap (Subtype.val : K → E) : Measure K)))) ∧
  Tendsto (fun j => (u j).mass) atTop (𝓝 μ.mass) ∧
  ∀ S : Set E, μ (frontier S) = 0 →
    Tendsto (fun j => u j S) atTop (𝓝 (μ S))

def MeasureExtractionSpec : Prop :=
  ∀ {E : Type} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {K : Set E}, IsCompact K →
    ∀ (u v : ℕ → FiniteMeasure E) (B : ℝ≥0),
    (∀ j, (u j).mass ≤ B ∧ u j Kᶜ = 0) →
    (∀ j, (v j).mass ≤ B ∧ v j Kᶜ = 0) →
    ∃ (φ : ℕ → ℕ) (μ ν : FiniteMeasure E), StrictMono φ ∧
      CompactMeasureLimit K (u ∘ φ) μ ∧ CompactMeasureLimit K (v ∘ φ) ν

end FourVolumeAnalysis.AN17
