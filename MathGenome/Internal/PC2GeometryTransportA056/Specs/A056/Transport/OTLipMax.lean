import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMoments

open MeasureTheory
namespace A056.OT.Spec

/-- A real maximum over the entire unit Lipschitz class. -/
def lipMax : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] (μ ν : Pp X 1 le_rfl),
    ∃ h : X → ℝ, LipschitzWith 1 h ∧
      ∀ g : X → ℝ, LipschitzWith 1 g →
        (∫ x, g x ∂(μ.law : Measure X)) - (∫ x, g x ∂(ν.law : Measure X)) ≤
        (∫ x, h x ∂(μ.law : Measure X)) - (∫ x, h x ∂(ν.law : Measure X))

end A056.OT.Spec
