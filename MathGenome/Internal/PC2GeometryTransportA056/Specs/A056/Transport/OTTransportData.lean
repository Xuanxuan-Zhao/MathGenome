import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPotential
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace A056.OTTransportData

/-- Input laws and Borel density versions in AN20-D01-01. -/
def Input {n : ℕ} (μ ν : ProbabilityMeasure (E n)) (f g : E n → ℝ≥0∞)
    (Λ : Set (E n)) : Prop :=
  Measurable f ∧ Measurable g ∧
  (μ : Measure (E n)) = (euclideanVolume n).withDensity f ∧
  (ν : Measure (E n)) = (euclideanVolume n).withDensity g ∧
  Bornology.IsBounded (μ : Measure (E n)).support ∧
  Bornology.IsBounded Λ ∧ IsOpen Λ ∧ Convex ℝ Λ ∧
  (∀ᵐ y ∂(ν : Measure (E n)), y ∈ Λ) ∧
  (∀ᵐ y ∂(euclideanVolume n).restrict Λ, 0 < g y) ∧
  ∀ y ∉ Λ, g y = 0

/-- Properties of a given solution. The real codomain enforces finiteness of u.
The inverse representative is unconstrained outside the target. -/
def Solution {n : ℕ} (μ ν : ProbabilityMeasure (E n)) (Λ : Set (E n))
    (u : E n → ℝ) (T S : E n → E n) : Prop :=
  let φ : E n → EReal := fun x => u x
  let ψ := OTPotential.conjugate φ
  ConvexOn ℝ Set.univ u ∧ (∃ K, LipschitzWith K u) ∧
  (∀ x, OTPotential.subdifferential φ x ⊆ closure Λ) ∧
  OT.IsOptimalMap (fun z => ((‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)) μ ν T ∧
  (∀ᵐ x ∂(μ : Measure (E n)), HasGradientAt u (T x) x) ∧
  Λ ⊆ OTPotential.finiteDomain ψ ∧
  LocallyLipschitzOn Λ (OTPotential.realPart ψ) ∧
  Measurable S ∧
  (∀ᵐ y ∂(euclideanVolume n).restrict Λ, OTPotential.HasGradientAt ψ (S y) y) ∧
  ∀ᵐ x ∂(μ : Measure (E n)), S (T x) = x

namespace Spec

def InputType := ∀ {n : ℕ}, ProbabilityMeasure (E n) → ProbabilityMeasure (E n) →
  (E n → ℝ≥0∞) → (E n → ℝ≥0∞) → Set (E n) → Prop

def SolutionType := ∀ {n : ℕ}, ProbabilityMeasure (E n) → ProbabilityMeasure (E n) →
  Set (E n) → (E n → ℝ) → (E n → E n) → (E n → E n) → Prop

end Spec
end A056.OTTransportData
