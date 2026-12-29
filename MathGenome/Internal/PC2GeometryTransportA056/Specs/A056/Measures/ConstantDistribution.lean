import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothConvolution

open MeasureTheory
namespace A056.Smoothing.Spec

def constantFunction : Prop :=
  ∀ {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ), IsOpen Ω → IsPreconnected Ω →
    LocallyIntegrableOn u Ω →
    (∀ v, weak Ω [v] (byFunction Ω u) 0) →
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict Ω, u x = c

/-- Equality of local signed Radon measures by their actions on all continuous
compactly supported tests on the open domain. -/
def constantMeasure : Prop :=
  ∀ {d : ℕ} (Ω : Set (E d)) (μ : LocalVectorMeasure Ω ℝ), IsOpen Ω → IsPreconnected Ω →
    (∀ v, weak Ω [v] (byVector μ) 0) →
    ∃ c : ℝ, ∀ φ : E d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      byVector μ φ = (∫ x in Ω, φ x) * c

end A056.Smoothing.Spec
