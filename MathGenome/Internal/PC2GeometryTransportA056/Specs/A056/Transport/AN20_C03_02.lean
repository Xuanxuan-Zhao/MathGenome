import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C01_01
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTContactChains

open MeasureTheory
namespace A056.OT.Spec

def general_contact : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
    [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {π : ProbabilityMeasure (X × Y)}
    {c : X × Y → ℝ} {a : X → ℝ} {b : Y → ℝ} {Γ : Set (X × Y)},
    Continuous c → (∃ L : ℝ, ∀ p, L ≤ c p) →
    Measurable a → Measurable b → Integrable a (μ : Measure X) →
    Integrable b (ν : Measure Y) → (∀ x y, c (x,y) ≤ a x + b y) →
    π ∈ couplings μ ν → MeasurableSet Γ → CostCyclicallyMonotone (fun p => (c p : EReal)) Γ →
    (∀ᵐ p ∂(π : Measure (X × Y)), p ∈ Γ) →
    IsOptimalPlan (fun p => (c p : EReal)) μ ν π ∧
    ∃ (f : X → EReal) (g : Y → EReal), Measurable f ∧ Measurable g ∧
      (∀ᵐ x ∂(μ : Measure X), f x = ((f x).toReal : EReal)) ∧
      (∀ᵐ y ∂(ν : Measure Y), g y = ((g y).toReal : EReal)) ∧
      Integrable (fun x => (f x).toReal) (μ : Measure X) ∧
      Integrable (fun y => (g y).toReal) (ν : Measure Y) ∧
      (∀ x y (r s : ℝ), f x = r → g y = s → r + s ≤ c (x,y)) ∧
      (∀ᵐ p ∂(π : Measure (X × Y)), ∃ r s : ℝ, f p.1 = r ∧ g p.2 = s ∧ r + s = c p)

end A056.OT.Spec
