import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData

open MeasureTheory Filter Topology
namespace A056.OT.Spec

/-- AN-20, Proposition 2.1.4, lower semicontinuity under narrow convergence.
The extended liminf permits distances escaping to infinity. -/
def wp_le_liminf : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
    {μ ν : ℕ → Pp X p hp} {a b : Pp X p hp},
    Tendsto (fun n => (μ n).law) atTop (𝓝 a.law) →
    Tendsto (fun n => (ν n).law) atTop (𝓝 b.law) →
    (Wp a b : EReal) ≤ liminf (fun n => (Wp (μ n) (ν n) : EReal)) atTop

end A056.OT.Spec
