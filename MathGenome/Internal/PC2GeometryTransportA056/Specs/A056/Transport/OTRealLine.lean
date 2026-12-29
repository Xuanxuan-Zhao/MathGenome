import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_04
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_06

open MeasureTheory
namespace A056.OT.RealLine.Spec
open OTPotential

def volume_map : Prop :=
  MeasurePreserving lineIsometry (euclideanVolume 1) volume

def subgradient_iff : Prop :=
  ∀ (φ : ℝ → EReal) (x y : E 1),
    y ∈ subdifferential (φ ∘ lineIsometry) x ↔
      lineIsometry y ∈ subdifferential φ (lineIsometry x)

def gradient_map : Prop :=
  ∀ (φ : E 1 → EReal) (x : E 1), OTPotential.DifferentiableAt φ x →
    OTPotential.DifferentiableAt (φ ∘ lineIsometry.symm) (lineIsometry x) ∧
    OTPotential.gradient (φ ∘ lineIsometry.symm) (lineIsometry x) =
      lineIsometry (OTPotential.gradient φ x)

def cost_map : Prop :=
  ∀ (π : ProbabilityMeasure (E 1 × E 1)),
    planCost (fun z : ℝ × ℝ => ↑(‖z.1 - z.2‖ ^ 2 / 2 : ℝ))
      (π.map (Prod.map lineIsometry lineIsometry)) =
    planCost (fun z => ↑(‖z.1 - z.2‖ ^ 2 / 2 : ℝ)) π

def graph_map : Prop :=
  ∀ (μ : ProbabilityMeasure (E 1)) (T : E 1 → E 1) (hT : Measurable T),
    ∃ h : Measurable (lineIsometry ∘ T ∘ lineIsometry.symm),
      (graphLaw μ T hT).map (Prod.map lineIsometry lineIsometry) =
        graphLaw (μ.map lineIsometry) (lineIsometry ∘ T ∘ lineIsometry.symm) h

def optimal_of_contact : Prop :=
  ∀ {μ ν : ProbabilityMeasure (ℝ)} {π : ProbabilityMeasure (ℝ × ℝ)},
    Integrable (fun x => ‖x‖ ^ 2) (μ : Measure (ℝ)) →
    Integrable (fun x => ‖x‖ ^ 2) (ν : Measure (ℝ)) → π ∈ couplings μ ν →
    ∀ {φ : ℝ → EReal}, ProperConvex φ → LowerSemicontinuous φ →
    (∀ᵐ z ∂(π : Measure (ℝ × ℝ)), z.2 ∈ subdifferential φ z.1) →
    IsOptimalPlan (fun z => ↑(‖z.1 - z.2‖ ^ 2 / 2 : ℝ)) μ ν π

def brenier : Prop :=
  ∀ {μ ν : ProbabilityMeasure (ℝ)},
    HasFiniteMoment 2 μ → HasFiniteMoment 2 ν →
    (μ : Measure (ℝ)) ≪ volume →
    let c : ℝ × ℝ → EReal := fun z => ((‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)
    (∃! π, IsOptimalPlan c μ ν π) ∧ monge c μ ν = kantorovich c μ ν ∧
    ∃ T : ℝ → ℝ, ∃ hT : IsOptimalMap c μ ν T,
      IsOptimalPlan c μ ν (graphLaw μ T hT.1.1) ∧
      (∀ S : ℝ → ℝ, IsOptimalMap c μ ν S → S =ᵐ[(μ : Measure (ℝ))] T) ∧
      ∃ φ : ℝ → EReal, OTPotential.ProperConvex φ ∧ LowerSemicontinuous φ ∧
        ∀ᵐ x ∂(μ : Measure (ℝ)), OTPotential.DifferentiableAt φ x ∧
          T x = OTPotential.gradient φ x

end A056.OT.RealLine.Spec
