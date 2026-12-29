import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData

open MeasureTheory Filter Topology
namespace A056.OT.Spec

/-- AN-20, The metric topology. Boundedness makes the real supremum
meaningful at every radius, including for the entire initial segment. -/
def wassersteinTopology : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
    (μ : ℕ → Pp X p hp) (ν : Pp X p hp) (o : X),
    let transport := Tendsto (fun j => Wp (μ j) ν) atTop (𝓝 0)
    let narrow := Tendsto (fun j => (μ j).law) atTop (𝓝 ν.law)
    let moments := narrow ∧
      Tendsto (fun j => ∫ x, dist o x ^ p ∂(μ j).law.toMeasure) atTop
        (𝓝 (∫ x, dist o x ^ p ∂ν.law.toMeasure))
    let tail := fun (R : ℝ) (j : ℕ) =>
      ∫ x in {x | R < dist o x}, dist o x ^ p ∂(μ j).law.toMeasure
    let tails := narrow ∧ (∀ R, BddAbove (Set.range (tail R))) ∧
      Tendsto (fun R => ⨆ j, tail R j) atTop (𝓝 0)
    (transport → moments) ∧ (moments → tails) ∧ (tails → transport)

end A056.OT.Spec
