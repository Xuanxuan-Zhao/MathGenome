import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntegral

open MeasureTheory Filter
open scoped ENNReal
namespace A056.OT.Spec

def integral_congr_ae : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → EReal},
    f =ᵐ[μ] g → integral μ f = integral μ g

def integral_mono_ae : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → EReal},
    f ≤ᵐ[μ] g → integral μ f ≤ integral μ g

def integral_add : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → EReal},
    Admissible μ f → Admissible μ g →
    Admissible μ (fun x => f x + g x) ∧
    integral μ (fun x => f x + g x) = integral μ f + integral μ g

def integral_nonneg_part : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → EReal},
    (∀ᵐ x ∂μ, 0 ≤ f x) → integral μ f = ((∫⁻ x, (f x).toENNReal ∂μ) : EReal)

def integral_real : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ},
    Integrable f μ → integral μ (fun x => (f x : EReal)) = (((∫ x, f x ∂μ) : ℝ) : EReal)

def integral_map : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {T : X → Y} {f : Y → EReal}, AEMeasurable T μ → AEMeasurable f (μ.map T) →
    integral (μ.map T) f = integral μ (f ∘ T)

def integral_shift : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → EReal} {b : ℝ}, Measurable f → (∀ x, (b : EReal) ≤ f x) →
    Admissible μ f ∧ integral μ f =
      ((∫⁻ x, (f x - (b : EReal)).toENNReal ∂μ) : EReal) + ((μ.real Set.univ * b : ℝ) : EReal)

end A056.OT.Spec
