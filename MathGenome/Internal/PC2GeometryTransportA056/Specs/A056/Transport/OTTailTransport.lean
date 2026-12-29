import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData

open MeasureTheory Filter Topology
namespace A056.OT.Spec

/-- Uniform vanishing in epsilon form, avoiding a potentially unbounded real supremum. -/
def tailTransport : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
    (o : X) (ν : ℕ → Pp X p hp) (μ : Pp X p hp),
    Tendsto (fun j => (ν j).law) atTop (𝓝 μ.law) →
    (∀ η : ℝ, 0 < η → ∀ᶠ R : ℝ in atTop, ∀ j,
      (∫ x in {x | R < dist o x}, dist o x ^ p ∂((ν j).law : Measure X)) ≤ η) →
    Tendsto (fun j => Wp (ν j) μ) atTop (𝓝 0)

end A056.OT.Spec
