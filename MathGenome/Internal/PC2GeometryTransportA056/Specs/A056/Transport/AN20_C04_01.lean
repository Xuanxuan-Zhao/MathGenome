import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPowerOptimum
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMoments

namespace A056.OT.Spec
universe u

def wp_triangle : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
    (μ ν η : Pp X p hp), Wp μ η ≤ Wp μ ν + Wp ν η

def wp_metric : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (p : ℝ) (hp : 1 ≤ p),
    ∃ m : MetricSpace (Pp X p hp), m.dist = Wp

def wassersteinMetric : Prop :=
  momentAtIff.{u} ∧ couplingMoment.{u} ∧ wp_attained.{u} ∧ wp_rpow.{u} ∧
  wp_nonneg.{u} ∧ wp_eq_zero_iff.{u} ∧ wp_symm.{u} ∧ wp_triangle.{u} ∧
  wp_metric.{u} ∧ wp_dirac.{u}

end A056.OT.Spec
