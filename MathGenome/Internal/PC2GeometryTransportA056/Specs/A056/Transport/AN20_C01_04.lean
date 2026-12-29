import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C01_01
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData

open MeasureTheory
open scoped RealInnerProductSpace
namespace A056.OT.Spec

-- General measurable spaces suffice for the projection arguments.
def marginal_shift : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {π : ProbabilityMeasure (X × Y)}
    {c : X × Y → EReal} {a : X → ℝ} {b : Y → ℝ},
    π ∈ couplings μ ν → (IsCost c ∨ Admissible (π : Measure (X × Y)) c) →
    Measurable a → Measurable b → Integrable a (μ : Measure X) → Integrable b (ν : Measure Y) →
    Admissible (π : Measure (X × Y)) (fun z => c z + ↑(a z.1 + b z.2 : ℝ)) ∧
    planCost (fun z => c z + ↑(a z.1 + b z.2 : ℝ)) π =
      planCost c π + ↑((∫ x, a x ∂(μ : Measure X)) + (∫ y, b y ∂(ν : Measure Y)) : ℝ)

def integrable_representative : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : X → ℝ},
    Integrable a μ → ∃ a' : X → ℝ, Measurable a' ∧ Integrable a' μ ∧
      a =ᵐ[μ] a' ∧ (∫ x, a x ∂μ) = ∫ x, a' x ∂μ

def marginal_shift_congr : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {π : ProbabilityMeasure (X × Y)}
    (c : X × Y → EReal) {a a' : X → ℝ} {b b' : Y → ℝ},
    π ∈ couplings μ ν → a =ᵐ[(μ : Measure X)] a' → b =ᵐ[(ν : Measure Y)] b' →
    (∀ᵐ z ∂(π : Measure (X × Y)), a z.1 = a' z.1 ∧ b z.2 = b' z.2) ∧
    planCost (fun z => c z + ↑(a z.1 + b z.2 : ℝ)) π =
      planCost (fun z => c z + ↑(a' z.1 + b' z.2 : ℝ)) π

def quadratic_identity : Prop :=
  ∀ {d : ℕ} {μ ν : ProbabilityMeasure (E d)} {π : ProbabilityMeasure (E d × E d)},
    Integrable (fun x => ‖x‖ ^ 2) (μ : Measure (E d)) →
    Integrable (fun x => ‖x‖ ^ 2) (ν : Measure (E d)) → π ∈ couplings μ ν →
    Integrable (fun z => ⟪z.1, z.2⟫) (π : Measure (E d × E d)) ∧
    Integrable (fun z => ‖z.1 - z.2‖ ^ 2 / 2) (π : Measure (E d × E d)) ∧
    planCost (fun z => ↑(‖z.1 - z.2‖ ^ 2 / 2 : ℝ)) π =
      ↑(((∫ x, ‖x‖ ^ 2 ∂(μ : Measure (E d))) + (∫ y, ‖y‖ ^ 2 ∂(ν : Measure (E d)))) / 2 -
        (∫ z, ⟪z.1, z.2⟫ ∂(π : Measure (E d × E d))) : ℝ)

def quadratic_optimal_iff : Prop :=
  ∀ {d : ℕ} {μ ν : ProbabilityMeasure (E d)} {π : ProbabilityMeasure (E d × E d)},
    Integrable (fun x => ‖x‖ ^ 2) (μ : Measure (E d)) →
    Integrable (fun x => ‖x‖ ^ 2) (ν : Measure (E d)) →
    (IsOptimalPlan (fun z => ↑(‖z.1 - z.2‖ ^ 2 / 2 : ℝ)) μ ν π ↔
      π ∈ couplings μ ν ∧ ∀ ρ ∈ couplings μ ν,
        (∫ z, ⟪z.1, z.2⟫ ∂(ρ : Measure (E d × E d))) ≤
        (∫ z, ⟪z.1, z.2⟫ ∂(π : Measure (E d × E d))))

end A056.OT.Spec
