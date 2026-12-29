import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData

open MeasureTheory
noncomputable section
namespace A056.OT

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

abbrev hasFiniteMoment (p : ℝ) (μ : ProbabilityMeasure X) : Prop :=
  HasFiniteMoment p μ

abbrev MomentLaw (X : Type*) [MetricSpace X] [MeasurableSpace X] (p : ℝ) (hp : 1 ≤ p) :=
  Pp X p hp

variable {p : ℝ} {hp : 1 ≤ p}

abbrev underlyingLaw (μ : Pp X p hp) : ProbabilityMeasure X := μ.law

abbrev distancePowerCost (p : ℝ) (z : X × X) : EReal := powerCost p z

abbrev wasserstein (μ ν : Pp X p hp) : ℝ := Wp μ ν

abbrev isPowerOptimal (μ ν : Pp X p hp) (π : ProbabilityMeasure (X × X)) : Prop :=
  IsPowerOptimal μ ν π

end A056.OT
