import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMoments

open MeasureTheory Filter Topology
namespace A056.OT.Spec

def uniformTails : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X]
    {p : ℝ} {hp : 1 ≤ p} (o : X) (μ : ℕ → Pp X p hp) (ν : Pp X p hp),
    Tendsto (fun j => (μ j).law) atTop (𝓝 ν.law) →
    Tendsto (fun j => ∫ x, dist o x ^ p ∂((μ j).law : Measure X)) atTop
      (𝓝 (∫ x, dist o x ^ p ∂(ν.law : Measure X))) →
    let tail := fun (R : ℝ) (j : ℕ) =>
      ∫ x in {x | R < dist o x}, dist o x ^ p ∂((μ j).law : Measure X)
    (∀ R, BddAbove (Set.range (tail R))) ∧
      Tendsto (fun R => ⨆ j, tail R j) atTop (𝓝 0)

end A056.OT.Spec
