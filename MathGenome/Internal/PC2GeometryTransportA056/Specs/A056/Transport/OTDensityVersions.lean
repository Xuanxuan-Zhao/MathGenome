import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntegralRules
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

open MeasureTheory Filter
open scoped ENNReal
namespace A056.OT.Spec

/-- On Borel spaces measurability here is Borel measurability. -/
def density_exists : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ σ : Measure X} [IsProbabilityMeasure μ] [SigmaFinite σ],
    μ ≪ σ → ∃ u : X → ℝ≥0∞, Measurable u ∧ σ.withDensity u = μ ∧
      (∀ᵐ x ∂σ, u x < ∞) ∧ ∀ᵐ x ∂μ, 0 < u x ∧ u x < ∞

def density_bounds : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ σ : Measure X} [IsFiniteMeasure μ] {u : X → ℝ≥0∞},
    AEMeasurable u σ → σ.withDensity u = μ →
      (∀ᵐ x ∂σ, u x < ∞) ∧ ∀ᵐ x ∂μ, 0 < u x ∧ u x < ∞

def density_null : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ σ : Measure X} {u : X → ℝ≥0∞},
    AEMeasurable u σ → σ.withDensity u = μ →
    ∀ s : Set X, μ s = 0 ↔ σ (s ∩ {x | 0 < u x}) = 0

def density_ae : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ σ : Measure X} {u : X → ℝ≥0∞},
    AEMeasurable u σ → σ.withDensity u = μ →
    ∀ p : X → Prop, (∀ᵐ x ∂μ, p x) ↔ ∀ᵐ x ∂σ, 0 < u x → p x

def density_version : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ σ : Measure X} {u : X → ℝ≥0∞},
    AEMeasurable u σ → σ.withDensity u = μ →
    ∃ v : X → ℝ≥0∞, Measurable v ∧ u =ᵐ[σ] v ∧ u =ᵐ[μ] v ∧ σ.withDensity v = μ

def density_unique : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {σ : Measure X} [SigmaFinite σ] {u v : X → ℝ≥0∞},
    AEMeasurable u σ → AEMeasurable v σ → σ.withDensity u = σ.withDensity v → u =ᵐ[σ] v

def density_lintegral : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ σ : Measure X} [IsFiniteMeasure μ] {u : X → ℝ≥0∞},
    AEMeasurable u σ → σ.withDensity u = μ → ∀ h : X → ℝ≥0∞,
      (∫⁻ x, h x ∂μ) = ∫⁻ x, u x * h x ∂σ

def density_real_integral : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ σ : Measure X} [IsFiniteMeasure μ] {u : X → ℝ≥0∞},
    AEMeasurable u σ → σ.withDensity u = μ → ∀ h : X → ℝ,
      (∫ x, h x ∂μ) = ∫ x, (u x).toReal * h x ∂σ

def density_integral : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ σ : Measure X} [IsFiniteMeasure μ] {u : X → ℝ≥0∞},
    AEMeasurable u σ → σ.withDensity u = μ → ∀ h : X → EReal,
      integral μ h = ((∫⁻ x, u x * (h x).toENNReal ∂σ) : EReal) -
        ((∫⁻ x, u x * (-h x).toENNReal ∂σ) : EReal)

def density_ratio : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ σ : Measure X} [IsFiniteMeasure μ] {u : X → ℝ≥0∞},
    AEMeasurable u σ → σ.withDensity u = μ → ∀ h : X → ℝ≥0∞,
      (∫⁻ x, h x / u x ∂μ) = ∫⁻ x, {y | 0 < u y}.indicator h x ∂σ

def density_map_bounds : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν σ : Measure Y} [IsFiniteMeasure ν] {u : Y → ℝ≥0∞} {T : X → Y},
    AEMeasurable u σ → σ.withDensity u = ν → AEMeasurable T μ → μ.map T = ν →
    ∀ᵐ x ∂μ, 0 < u (T x) ∧ u (T x) < ∞

end A056.OT.Spec
