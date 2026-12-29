import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTContinuityEquation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTACData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTHopfBounds

open MeasureTheory ProbabilityTheory Set A056.Transport
open scoped BoundedContinuousFunction NNReal
namespace A056.OT.Dynamic.Spec

def actionTest : Prop :=
  ∀ {n : ℕ} {a b : ℝ} {μ : Curve n a b} {K : Kernel ℝ (E n)} {v : Velocity n},
    AdmissibleVelocity μ K v → ∀ s t : Icc a b, s < t →
    ∀ (f : E n →ᵇ ℝ) {L : ℝ≥0}, LipschitzWith L f →
    (∫ x, hopfLax (t.val - s.val) f x ∂K t) - (∫ x, f x ∂K s) ≤
      (∫ r in s.val..t.val, (energy K v r).toReal) / 2

def actionSquare : Prop :=
  ∀ {n : ℕ} {a b : ℝ} {μ : Curve n a b} {K : Kernel ℝ (E n)} {v : Velocity n},
    AdmissibleVelocity μ K v → ∀ s t : Icc a b, s ≤ t →
    Wp (μ s) (μ t) ^ 2 ≤ (t.val - s.val) * ∫ r in s.val..t.val, (energy K v r).toReal

def actionLength : Prop :=
  ∀ {n : ℕ} {a b : ℝ} {μ : Curve n a b} {K : Kernel ℝ (E n)} {v : Velocity n},
    AdmissibleVelocity μ K v → ∀ s t : Icc a b, s ≤ t →
    Wp (μ s) (μ t) ≤ ∫ r in s.val..t.val, Real.sqrt (energy K v r).toReal

def actionSpeed : Prop :=
  ∀ {n : ℕ} {a b : ℝ} {μ : Curve n a b} {K : Kernel ℝ (E n)} {v : Velocity n},
    AdmissibleVelocity μ K v →
    ∀ [m : MetricSpace (Pp (E n) 2 one_le_two)], m.dist = Wp →
    ∀ u : ℝ → Pp (E n) 2 one_le_two, (∀ t : Icc a b, u t = μ t) →
    AC2 u a b ∧ (∀ᵐ r ∂volume.restrict (Ioo a b),
      HasMetricSpeed u (Icc a b) r (metricSpeed u (Icc a b) r) ∧
      metricSpeed u (Icc a b) r ≤ Real.sqrt (energy K v r).toReal)

end A056.OT.Dynamic.Spec
