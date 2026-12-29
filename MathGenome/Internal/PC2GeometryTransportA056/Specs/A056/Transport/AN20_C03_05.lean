import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPotential
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory
namespace A056.OTPotential.Spec

def convex_gradient : Prop :=
  ∀ {d : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ] {φ : E d → EReal},
    μ ≪ euclideanVolume d → ProperConvex φ → LowerSemicontinuous φ →
    (∀ᵐ x ∂μ, x ∈ finiteDomain φ) →
    (∀ᵐ x ∂μ, DifferentiableAt φ x ∧ subdifferential φ x = {gradient φ x}) ∧
    ∃ g : E d → E d, Measurable g ∧
      (∀ x, DifferentiableAt φ x → g x = gradient φ x) ∧
      (∀ x, x ∉ interior (finiteDomain φ) → g x = 0) ∧
      g =ᵐ[μ] gradient φ

end A056.OTPotential.Spec
