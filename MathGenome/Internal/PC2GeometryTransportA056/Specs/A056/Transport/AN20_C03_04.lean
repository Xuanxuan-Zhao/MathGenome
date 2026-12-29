import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C01_04
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPotential
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTCycles
import Mathlib.Topology.Semicontinuity.Basic

open MeasureTheory
namespace A056.OT.Spec
open OTPotential

def optimal_of_contact : Prop :=
  ∀ {d : ℕ} {μ ν : ProbabilityMeasure (E d)} {π : ProbabilityMeasure (E d × E d)},
    Integrable (fun x => ‖x‖ ^ 2) (μ : Measure (E d)) →
    Integrable (fun x => ‖x‖ ^ 2) (ν : Measure (E d)) → π ∈ couplings μ ν →
    ∀ {φ : E d → EReal}, ProperConvex φ → LowerSemicontinuous φ →
    (∀ᵐ z ∂(π : Measure (E d × E d)), z.2 ∈ subdifferential φ z.1) →
    IsOptimalPlan (fun z => ↑(‖z.1 - z.2‖ ^ 2 / 2 : ℝ)) μ ν π

def optimal_of_quadratic_cycles : Prop :=
  ∀ {d : ℕ} {μ ν : ProbabilityMeasure (E d)} {π : ProbabilityMeasure (E d × E d)},
    Integrable (fun x => ‖x‖ ^ 2) (μ : Measure (E d)) →
    Integrable (fun x => ‖x‖ ^ 2) (ν : Measure (E d)) → π ∈ couplings μ ν →
    ∀ {Γ : Set (E d × E d)}, Γ.Nonempty →
    CostCyclicallyMonotone (fun z => ↑(‖z.1 - z.2‖ ^ 2 / 2 : ℝ)) Γ →
    (∀ᵐ z ∂(π : Measure (E d × E d)), z ∈ Γ) →
    IsOptimalPlan (fun z => ↑(‖z.1 - z.2‖ ^ 2 / 2 : ℝ)) μ ν π

end A056.OT.Spec
