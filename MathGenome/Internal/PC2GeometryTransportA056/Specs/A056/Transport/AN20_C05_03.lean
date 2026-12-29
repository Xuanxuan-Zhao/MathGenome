import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPathExtension

open MeasureTheory A056.Transport
namespace A056.OT.Spec

/-- AN-20, 2.2.3. Representation of a prescribed constant-speed geodesic. -/
def representation : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p},
    1 < p → ∀ μ : unitInterval → Pp X p hp,
    (∀ s t : unitInterval, Wp (μ s) (μ t) =
      |(s : ℝ) - (t : ℝ)| * Wp (μ 0) (μ 1)) →
    ∃ π : ProbabilityMeasure (Geo X),
      (∀ t : unitInterval, π.map (Geo.eval t) = (μ t).law) ∧
      IsPowerOptimal (μ 0) (μ 1) (π.map Geo.endpoints)

end A056.OT.Spec
