import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTQuantile
import Mathlib.MeasureTheory.Measure.Support

open MeasureTheory Set
namespace A056.OT.Spec

def exists_strictPowerOptimal : Prop :=
  ∀ {p : ℝ} (hp : 1 < p) (μ ν : Pp ℝ p hp.le), ∃ π, IsPowerOptimal μ ν π

def strictPower_support : Prop :=
  ∀ {p : ℝ} (hp : 1 < p) (μ ν : Pp ℝ p hp.le) (π : ProbabilityMeasure (ℝ × ℝ)),
    IsPowerOptimal μ ν π →
    ∀ z ∈ (π : Measure (ℝ × ℝ)).support, ∀ w ∈ (π : Measure (ℝ × ℝ)).support,
      z.1 < w.1 → z.2 ≤ w.2

def strictPower_joint_cdf : Prop :=
  ∀ {p : ℝ} (hp : 1 < p) (μ ν : Pp ℝ p hp.le) (π : ProbabilityMeasure (ℝ × ℝ)),
    IsPowerOptimal μ ν π → ∀ x y : ℝ,
    (π : Measure (ℝ × ℝ)) (Iic x ×ˢ Iic y) =
      ENNReal.ofReal (min (Transport.cdf μ.law x) (Transport.cdf ν.law y))

end A056.OT.Spec
