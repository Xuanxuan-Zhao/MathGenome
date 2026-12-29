import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTRelativeEntropy
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMoments

open MeasureTheory Real
open scoped ENNReal
namespace A056.OT.Spec

def gaussianMass_bounds : Prop :=
  ∀ (d : ℕ) {α : ℝ}, 0 < α → 0 < gaussianMass d α ∧ gaussianMass d α < ∞

def gaussianEntropy : Prop :=
  ∀ (d : ℕ) {α : ℝ}, 0 < α →
    ∃ m : ProbabilityMeasure (E d),
      (m : Measure (E d)) = (euclideanVolume d).withDensity
        (fun x => ENNReal.ofReal (exp (-α * ‖x‖ ^ 2) / (gaussianMass d α).toReal)) ∧
      ∀ μ : ProbabilityMeasure (E d), HasFiniteMoment 2 μ →
        entropy μ = relativeEntropy μ m +
          ((-α * (secondMoment μ).toReal - log (gaussianMass d α).toReal : ℝ) : EReal)

def entropy_admissible : Prop :=
  ∀ {d : ℕ} (μ : ProbabilityMeasure (E d)), HasFiniteMoment 2 μ →
    (μ : Measure (E d)) ≪ euclideanVolume d →
    Admissible (euclideanVolume d) (fun x =>
      ↑(entropyDensity μ (euclideanVolume d) x * log (entropyDensity μ (euclideanVolume d) x)))

def entropy_lowerBound : Prop :=
  ∀ {d : ℕ} (μ : ProbabilityMeasure (E d)), HasFiniteMoment 2 μ →
    ∀ {α : ℝ}, 0 < α →
      ((-α * (secondMoment μ).toReal - log (gaussianMass d α).toReal : ℝ) : EReal) ≤ entropy μ

end A056.OT.Spec
