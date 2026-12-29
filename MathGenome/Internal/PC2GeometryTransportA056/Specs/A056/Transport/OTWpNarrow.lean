import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData

open MeasureTheory Filter Topology
namespace A056.OT.Spec

/-- AN-20, The metric topology, (1) implies (2). -/
def wpNarrow : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
    (μ : ℕ → Pp X p hp) (ν : Pp X p hp) (o : X),
    Tendsto (fun j => Wp (μ j) ν) atTop (𝓝 0) →
    Tendsto (fun j => (μ j).law) atTop (𝓝 ν.law) ∧
    Tendsto (fun j => ∫ x, dist o x ^ p ∂(μ j).law.toMeasure) atTop
      (𝓝 (∫ x, dist o x ^ p ∂ν.law.toMeasure))

end A056.OT.Spec
