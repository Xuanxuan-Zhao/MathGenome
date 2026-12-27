import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.VectorMeasure.Defs

open MeasureTheory
open scoped ENNReal
universe u v
namespace Specs.JointAnalysis.AN03.C03_07

def nonnegative_change : Prop :=
  ∀ {X : Type u} [MeasurableSpace X]
    (μ ρ : Measure X) (w : X → ℝ≥0∞), Measurable w →
    (∀ E : Set X, MeasurableSet E → ρ E = ∫⁻ x in E, w x ∂μ) →
    ∀ (f : X → ℝ≥0∞) (_hf : Measurable f),
    (∫⁻ x, f x ∂ρ) = ∫⁻ x, f x * w x ∂μ

def scalar_change : Prop :=
  ∀ {X : Type u} [MeasurableSpace X]
    {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    (μ ρ : Measure X) (w : X → ℝ≥0∞), Measurable w →
    (∀ E : Set X, MeasurableSet E → ρ E = ∫⁻ x in E, w x ∂μ) →
    ∀ (f : X → K) (_hf : Measurable f) (_hi : Integrable f ρ),
    μ {x | w x = ∞ ∧ 0 < ‖f x‖ₑ} = 0 ∧
    Measurable (fun x => (w x).toReal • f x) ∧
    (∀ x, w x = ∞ → (w x).toReal • f x = 0) ∧
    (∀ᵐ x ∂μ, ‖(w x).toReal • f x‖ₑ = ‖f x‖ₑ * w x) ∧
    Integrable (fun x => (w x).toReal • f x) μ ∧
    (∫ x, f x ∂ρ) = ∫ x, (w x).toReal • f x ∂μ

def density_change : Prop :=
  ∀ {X : Type u} [MeasurableSpace X]
    {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    (μ ρ : Measure X) (w : X → ℝ≥0∞), Measurable w →
    (∀ E : Set X, MeasurableSet E → ρ E = ∫⁻ x in E, w x ∂μ) →
    ∀ (ν : VectorMeasure X K) (f : X → K)
    (_hf : Measurable f) (_hi : Integrable f ρ)
    (_hν : ∀ E : Set X, MeasurableSet E → ν E = ∫ x in E, f x ∂ρ),
    Measurable (fun x => (w x).toReal • f x) ∧
    Integrable (fun x => (w x).toReal • f x) μ ∧
    ∀ E : Set X, MeasurableSet E → ν E = ∫ x in E, (w x).toReal • f x ∂μ

def density_congr : Prop :=
  ∀ {X : Type u} [MeasurableSpace X]
    {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (μ ρ : Measure X) (w : X → ℝ≥0∞), Measurable w →
    (∀ E : Set X, MeasurableSet E → ρ E = ∫⁻ x in E, w x ∂μ) →
    ∀ (f g : X → K) (_he : f =ᵐ[ρ] g),
    (fun x => (w x).toReal • f x) =ᵐ[μ] (fun x => (w x).toReal • g x)

end Specs.JointAnalysis.AN03.C03_07
