import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_06

open MeasureTheory
namespace A056.OT.Spec

def polarFactorization : Prop :=
  ∀ {d : ℕ} {μ ν : ProbabilityMeasure (E d)} {S : E d → E d},
    HasFiniteMoment 2 μ → HasFiniteMoment 2 ν →
    (μ : Measure (E d)) ≪ euclideanVolume d →
    (ν : Measure (E d)) ≪ euclideanVolume d →
    IsTransportMap μ ν S →
    let c : E d × E d → EReal := fun z => ((‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)
    ∃ T : E d → E d, IsOptimalMap c μ ν T ∧
      (∃ φ : E d → EReal, OTPotential.ProperConvex φ ∧ LowerSemicontinuous φ ∧
        ∀ᵐ x ∂(μ : Measure (E d)), OTPotential.DifferentiableAt φ x ∧
          T x = OTPotential.gradient φ x) ∧
      ∃ U : E d → E d, IsTransportMap μ μ U ∧ S =ᵐ[(μ : Measure (E d))] T ∘ U ∧
        ∀ V : E d → E d, IsTransportMap μ μ V →
          S =ᵐ[(μ : Measure (E d))] T ∘ V → V =ᵐ[(μ : Measure (E d))] U

end A056.OT.Spec
