import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

noncomputable section
open MeasureTheory Metric
open scoped ENNReal

namespace A056

/-- Normalization for real exponents, used for s ≥ 0. -/
def c (s : ℝ) : ℝ≥0∞ :=
  if s = (⌊s⌋₊ : ℝ) then ω ⌊s⌋₊ / 2 ^ ⌊s⌋₊ else 1

/-- Empty members contribute zero. At exponent zero each nonempty member costs one. -/
def diameterCost {X : Type*} [EMetricSpace X] (s : ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨆ _ : A.Nonempty, ediam A ^ s

/-- Normalized content at scale δ, including unrestricted covers at δ = ∞. -/
def HContent {X : Type*} [EMetricSpace X] (s : ℝ) (δ : ℝ≥0∞) (A : Set X) : ℝ≥0∞ :=
  c s * ⨅ (U : ℕ → Set X) (_ : A ⊆ ⋃ i, U i) (_ : ∀ i, ediam (U i) ≤ δ),
    ∑' i, diameterCost s (U i)

/-- Normalized Hausdorff measure, evaluated as outer mass on arbitrary sets.
Use Mathlib's **dimH** for Hausdorff dimension. -/
def H {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s : ℝ) : Measure X :=
  c s • Measure.hausdorffMeasure s

/-- Pointwise majorization, including on null sets. -/
def upperIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (g : X → ℝ≥0∞) (_ : Measurable g) (_ : ∀ x, f x ≤ g x), ∫⁻ x, g x ∂μ

namespace HausdorffDataSpec

universe u
def cType := ℝ → ℝ≥0∞
def cValue : cType := fun s =>
  if s = (⌊s⌋₊ : ℝ) then ω ⌊s⌋₊ / 2 ^ ⌊s⌋₊ else 1

def diameterCostType := ∀ {X : Type u} [EMetricSpace X], ℝ → Set X → ℝ≥0∞
def diameterCostValue : diameterCostType.{u} :=
  fun {_} [_] s A => ⨆ _ : A.Nonempty, ediam A ^ s

def HContentType := ∀ {X : Type u} [EMetricSpace X], ℝ → ℝ≥0∞ → Set X → ℝ≥0∞
def HContentValue : HContentType.{u} := fun {X} [_] s δ A =>
  c s * ⨅ (U : ℕ → Set X) (_ : A ⊆ ⋃ i, U i) (_ : ∀ i, ediam (U i) ≤ δ),
    ∑' i, ⨆ _ : (U i).Nonempty, ediam (U i) ^ s

def HType := ∀ {X : Type u} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X], ℝ → Measure X
def HValue : HType.{u} := fun {_} [_] [_] [_] s => c s • Measure.hausdorffMeasure s

def upperIntegralType := ∀ {X : Type u} [MeasurableSpace X], Measure X → (X → ℝ≥0∞) → ℝ≥0∞
def upperIntegralValue : upperIntegralType.{u} := fun {X} [_] μ f =>
  ⨅ (g : X → ℝ≥0∞) (_ : Measurable g) (_ : ∀ x, f x ≤ g x), ∫⁻ x, g x ∂μ

def c_natCast : Prop := ∀ m : ℕ, c m = ω m / 2 ^ m
def c_of_not_natCast : Prop := ∀ s : ℝ, (∀ m : ℕ, s ≠ m) → c s = 1

end HausdorffDataSpec
end A056
