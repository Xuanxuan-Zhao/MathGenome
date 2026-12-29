import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTVelocityRiesz

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace A056.OT.Dynamic
open A056.Transport

def Spec.velocity : Prop :=
  ∀ {n : ℕ} {a b : ℝ}, a ≤ b →
  ∀ (μ : Curve n a b) (K : Kernel ℝ (E n)), Represents μ K →
  ∀ [m : MetricSpace (Law₂ n)], m.dist = Wp →
  ∀ f : ℝ → Law₂ n, (∀ t : Icc a b, f t = μ t) → AC2 f a b →
  ∃ v : Velocity n, AdmissibleVelocity μ K v ∧
    ∀ᵐ t ∂volume.restrict (Icc a b),
      rms (K t) (fun x => v (t,x)) ≤ metricSpeed f (Icc a b) t

end A056.OT.Dynamic
