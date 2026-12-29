import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTBrenierGraph

open MeasureTheory
namespace A056.OT.Spec

def brenier : Prop :=
  ∀ {d : ℕ} {μ ν : ProbabilityMeasure (E d)},
    HasFiniteMoment 2 μ → HasFiniteMoment 2 ν →
    (μ : Measure (E d)) ≪ euclideanVolume d →
    let c : E d × E d → EReal := fun z => ((‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)
    (∃! π, IsOptimalPlan c μ ν π) ∧ monge c μ ν = kantorovich c μ ν ∧
    ∃ T : E d → E d, ∃ hT : IsOptimalMap c μ ν T,
      IsOptimalPlan c μ ν (graphLaw μ T hT.1.1) ∧
      (∀ S : E d → E d, IsOptimalMap c μ ν S → S =ᵐ[(μ : Measure (E d))] T) ∧
      ∃ φ : E d → EReal, OTPotential.ProperConvex φ ∧ LowerSemicontinuous φ ∧
        ∀ᵐ x ∂(μ : Measure (E d)), OTPotential.DifferentiableAt φ x ∧
          T x = OTPotential.gradient φ x

end A056.OT.Spec
