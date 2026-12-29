import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTClosedEmbedding
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTRelativeEntropy

open MeasureTheory
namespace A056.OT.Spec

def relativeEntropy_map_isometry : Prop :=
  ∀ {X Z : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {i : X → Z}, Isometry i → ∀ μ m : ProbabilityMeasure X,
    relativeEntropy (μ.map i) (m.map i) = relativeEntropy μ m

def entropyGeodesicEmbedding : Prop :=
  ∀ {X Z : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {i : X → Z}, Isometry i → ∀ m : ProbabilityMeasure X,
    ∃ F : Pp X 2 (by norm_num) → Pp Z 2 (by norm_num),
      (∀ μ, (F μ).law = μ.law.map i) ∧
      (∀ μ ν, Wp (F μ) (F ν) = Wp μ ν) ∧
      ∀ (γ : unitInterval → Pp X 2 (by norm_num)) (K : ℝ),
        (∀ s t : unitInterval,
          Wp (F (γ s)) (F (γ t)) = |(s : ℝ) - t| * Wp (F (γ 0)) (F (γ 1)) ↔
          Wp (γ s) (γ t) = |(s : ℝ) - t| * Wp (γ 0) (γ 1)) ∧
        (∀ t : unitInterval,
          relativeEntropy (F (γ t)).law (m.map i) ≤
            ↑(1 - (t : ℝ)) * relativeEntropy (F (γ 0)).law (m.map i) +
            ↑(t : ℝ) * relativeEntropy (F (γ 1)).law (m.map i) -
            ((K / 2 * (t : ℝ) * (1 - (t : ℝ)) * Wp (F (γ 0)) (F (γ 1)) ^ 2 : ℝ) : EReal) ↔
          relativeEntropy (γ t).law m ≤
            ↑(1 - (t : ℝ)) * relativeEntropy (γ 0).law m +
            ↑(t : ℝ) * relativeEntropy (γ 1).law m -
            ((K / 2 * (t : ℝ) * (1 - (t : ℝ)) * Wp (γ 0) (γ 1) ^ 2 : ℝ) : EReal))

end A056.OT.Spec
