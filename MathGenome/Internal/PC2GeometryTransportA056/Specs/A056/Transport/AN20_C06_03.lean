import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTVelocity
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTStraightDisplacement

open MeasureTheory ProbabilityTheory Set A056.Transport
open scoped ENNReal
namespace A056.OT.Dynamic.Spec

def dynamic : Prop :=
  ∀ {n : ℕ} {a b : ℝ}, a ≤ b →
  ∀ μ : Curve n a b, Continuous (fun t => (μ t).law) →
  ∀ [m : MetricSpace (Law₂ n)], m.dist = Wp →
  ∀ f : ℝ → Law₂ n, (∀ t : Icc a b, f t = μ t) →
  (AC2 f a b ↔ ∃ K v, AdmissibleVelocity μ K v) ∧
  (AC2 f a b →
    ∃ K v, AdmissibleVelocity μ K v ∧
      (∀ᵐ t ∂volume.restrict (Icc a b),
        HasMetricSpeed f (Icc a b) t (metricSpeed f (Icc a b) t) ∧
        rms (K t) (fun x => v (t,x)) = metricSpeed f (Icc a b) t) ∧
      action a b K v = (∫⁻ t in Icc a b, ENNReal.ofReal (metricSpeed f (Icc a b) t ^ 2)) ∧
      ∀ L w, AdmissibleVelocity μ L w →
        (∀ᵐ t ∂volume.restrict (Icc a b),
          rms (K t) (fun x => v (t,x)) ≤ rms (L t) (fun x => w (t,x))) ∧
        action a b K v ≤ action a b L w ∧
        (action a b L w ≤ action a b K v →
          ∀ᵐ t ∂volume.restrict (Icc a b),
            rms (L t) (fun x => w (t,x)) = metricSpeed f (Icc a b) t))

def endpointMinimum : Prop :=
  ∀ {n : ℕ} (μ ν : Law₂ n),
    (∀ (γ : unitInterval → Law₂ n) (K : Kernel ℝ (E n)) (v : Velocity n), γ 0 = μ → γ 1 = ν →
      AdmissibleVelocity γ K v → ENNReal.ofReal (Wp μ ν ^ 2) ≤ action 0 1 K v) ∧
    ∃ (γ : unitInterval → Law₂ n) (K : Kernel ℝ (E n)) (v : Velocity n),
      IsDisplacementInterpolation μ ν γ ∧ IsWpGeodesicFrom μ ν γ ∧
      AdmissibleVelocity γ K v ∧ action 0 1 K v = ENNReal.ofReal (Wp μ ν ^ 2)

end A056.OT.Dynamic.Spec
