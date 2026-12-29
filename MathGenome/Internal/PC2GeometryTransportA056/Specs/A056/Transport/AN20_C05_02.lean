import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPaths
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C04_01

open MeasureTheory
open scoped unitInterval
namespace A056.Transport.Spec

def dynamical : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X], IsGeodesicSpace X →
    ∀ {p : ℝ} {hp : 1 ≤ p} (μ ν : OT.Pp X p hp) (π : ProbabilityMeasure (X × X)),
    OT.IsPowerOptimal μ ν π →
    letI := borel (Geo X)
    ∃ (ρ : ProbabilityMeasure (Geo X)) (c : I → OT.Pp X p hp),
      ρ.map Geo.endpoints = π ∧ (∀ t, (c t).law = ρ.map (Geo.eval t)) ∧
      c 0 = μ ∧ c 1 = ν ∧
      ∀ s t : I, OT.Wp (c s) (c t) = |(s : ℝ) - (t : ℝ)| * OT.Wp μ ν

def geodesicPp : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X], IsGeodesicSpace X →
    ∀ (p : ℝ) (hp : 1 ≤ p), ∃ m : MetricSpace (OT.Pp X p hp),
      m.dist = OT.Wp ∧ @IsGeodesicSpace (OT.Pp X p hp) m

end A056.Transport.Spec
