import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntegralRules

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction
namespace A056.OT.Spec

def pushforwardType := ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (_μ : ProbabilityMeasure X) (T : X → Y) (_hT : Measurable T), ProbabilityMeasure Y

noncomputable def pushforward {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (T : X → Y) (_hT : Measurable T) : ProbabilityMeasure Y :=
  μ.map T

/- The measurable identities apply in particular to the Borel spaces of AN-20,
with product Borel structure as in OTIntegral. -/
def pushforward_apply : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : ProbabilityMeasure X)
    {T : X → Y} {B : Set Y}, Measurable T → MeasurableSet B →
    (μ.map T : Measure Y) B = (μ : Measure X) (T ⁻¹' B)

def pushforward_lintegral : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : ProbabilityMeasure X)
    {T : X → Y} {h : Y → ℝ≥0∞}, Measurable T → AEMeasurable h (μ.map T : Measure Y) →
    (∫⁻ y, h y ∂(μ.map T : Measure Y)) = ∫⁻ x, h (T x) ∂(μ : Measure X)

def pushforward_integral : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : ProbabilityMeasure X)
    {T : X → Y} {h : Y → ℝ}, Measurable T → Integrable h (μ.map T : Measure Y) →
    Integrable (h ∘ T) (μ : Measure X) ∧
    (∫ y, h y ∂(μ.map T : Measure Y)) = ∫ x, h (T x) ∂(μ : Measure X)

def pushforward_extended : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : ProbabilityMeasure X)
    {T : X → Y} {h : Y → EReal} {b : ℝ}, Measurable T → Measurable h →
    (∀ y, (b : EReal) ≤ h y) →
    Admissible (μ.map T : Measure Y) h ∧ Admissible (μ : Measure X) (h ∘ T) ∧
    integral (μ.map T : Measure Y) h = integral (μ : Measure X) (h ∘ T)

def mem_couplings_iff : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : ProbabilityMeasure X}
    {ν : ProbabilityMeasure Y} {π : ProbabilityMeasure (X × Y)},
    π ∈ couplings μ ν ↔ (π : Measure (X × Y)).map Prod.fst = (μ : Measure X) ∧
      (π : Measure (X × Y)).map Prod.snd = (ν : Measure Y)

def integral_marginal_sum : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : ProbabilityMeasure X}
    {ν : ProbabilityMeasure Y} {π : ProbabilityMeasure (X × Y)} {h : X → ℝ} {k : Y → ℝ},
    π ∈ couplings μ ν → Integrable h (μ : Measure X) → Integrable k (ν : Measure Y) →
    Integrable (fun z => h z.1 + k z.2) (π : Measure (X × Y)) ∧
    (∫ z, h z.1 + k z.2 ∂(π : Measure (X × Y))) =
      (∫ x, h x ∂(μ : Measure X)) + ∫ y, k y ∂(ν : Measure Y)

def kantorovich_eq_iInf : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (c : X × Y → EReal)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y),
    kantorovich c μ ν = ⨅ π ∈ couplings μ ν, integral (π : Measure (X × Y)) c

def monge_eq_iInf : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (c : X × Y → EReal)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y),
    monge c μ ν = ⨅ T : X → Y, ⨅ _ : Measurable T ∧ μ.map T = ν,
      integral (μ : Measure X) (fun x => c (x, T x))

def monge_eq_top_of_empty : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (c : X × Y → EReal)
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y},
    (¬ ∃ T, IsTransportMap μ ν T) → monge c μ ν = ⊤

def probability_eq_of_tests : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {μ ν : ProbabilityMeasure X},
    (∀ f : X →ᵇ ℝ, (∫ x, f x ∂(μ : Measure X)) = ∫ x, f x ∂(ν : Measure X)) → μ = ν

end A056.OT.Spec
