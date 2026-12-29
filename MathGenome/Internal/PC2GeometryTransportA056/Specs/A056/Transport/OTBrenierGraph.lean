import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPotential
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Measure.Support

open MeasureTheory
namespace A056.OT.Spec
open OTPotential

def brenierGraph : Prop :=
  ∀ {d : ℕ} {μ ν : ProbabilityMeasure (E d)} {π : ProbabilityMeasure (E d × E d)},
    HasFiniteMoment 2 μ → HasFiniteMoment 2 ν →
    (μ : Measure (E d)) ≪ euclideanVolume d →
    IsOptimalPlan (fun z => ((‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)) μ ν π →
    ∃ φ : E d → EReal, ProperConvex φ ∧ LowerSemicontinuous φ ∧
      (∀ z ∈ (π : Measure (E d × E d)).support, z.2 ∈ subdifferential φ z.1) ∧
      (∃ z ∈ (π : Measure (E d × E d)).support, z.2 ∈ subdifferential φ z.1) ∧
      (∀ᵐ z ∂(π : Measure (E d × E d)), z.2 ∈ subdifferential φ z.1) ∧
      (∀ᵐ x ∂(μ : Measure (E d)), x ∈ finiteDomain φ) ∧
      ∃ T : E d → E d, ∃ hT : Measurable T,
        (∀ x, OTPotential.DifferentiableAt φ x → T x = OTPotential.gradient φ x) ∧
        (∀ᵐ x ∂(μ : Measure (E d)), OTPotential.DifferentiableAt φ x ∧
          T x = OTPotential.gradient φ x ∧ subdifferential φ x = {T x}) ∧
        (∀ᵐ z ∂(π : Measure (E d × E d)), z.2 = T z.1) ∧
        π = graphLaw μ T hT ∧ IsTransportMap μ ν T

end A056.OT.Spec
