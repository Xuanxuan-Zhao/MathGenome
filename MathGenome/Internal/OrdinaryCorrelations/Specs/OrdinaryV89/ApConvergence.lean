import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Integration conventions and limit results in Appendix A, paper.tex lines 5275–5294. -/

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

local infixr:25 " →ₛ " => SimpleFunc

universe u v

namespace Specs.OrdinaryV89.ApConvergence

def SimpleIntegralLevels : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) (s : α →ₛ ℝ≥0∞),
    (∀ r : ℝ≥0∞, MeasurableSet (s ⁻¹' {r})) ∧
    (∀ r t : ℝ≥0∞, r ≠ t → Disjoint (s ⁻¹' {r}) (s ⁻¹' {t})) ∧
    (∫⁻ x, s x ∂μ) = ∑ r ∈ s.range, r * μ (s ⁻¹' {r})

def SimpleIntegralCommonRefinement : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) (s t : α →ₛ ℝ≥0∞),
    (s + t).lintegral μ =
      ∑ p ∈ (s.pair t).range, (p.1 + p.2) * μ ((s ⁻¹' {p.1}) ∩ (t ⁻¹' {p.2}))

def SimpleIntegralLinear : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α)
    (ι : Type v) (I : Finset ι) (c : ι → ℝ≥0∞) (s : ι → α →ₛ ℝ≥0∞),
    (∑ i ∈ I, SimpleFunc.const α (c i) * s i).lintegral μ =
      ∑ i ∈ I, c i * (s i).lintegral μ

def SimpleIntegralMonotone : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) (s t : α →ₛ ℝ≥0∞),
    (∀ x, s x ≤ t x) → s.lintegral μ ≤ t.lintegral μ

def LowerIntegralConvention : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) (f : α → ℝ≥0∞),
    (∫⁻ x, f x ∂μ) = ⨆ (s : α →ₛ ℝ≥0∞) (_ : (⇑s) ≤ f), s.lintegral μ

/-- At stage `n` the value is the largest multiple of `2⁻ⁿ` below both `n` and `f x`.
The statement includes the case `f x = ∞`, where this value is `n`. -/
def DyadicSimpleApproximation : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (f : α → ℝ≥0∞), Measurable f →
    ∃ s : ℕ → α →ₛ ℝ≥0∞, Monotone s ∧
      (∀ n x, IsGreatest
        {r : ℝ≥0∞ | r ≤ f x ∧ ∃ k : ℕ, k ≤ n * 2 ^ n ∧ r = (k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n}
        (s n x)) ∧
      (∀ x, (⨆ n, s n x) = f x)

def NonnegativeMonotoneConvergence : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) (F : ℕ → α → ℝ≥0∞),
    (∀ n, AEMeasurable (F n) μ) →
    (∀ᵐ x ∂μ, Monotone (fun n => F n x)) →
    (∫⁻ x, ⨆ n, F n x ∂μ) = (⨆ n, ∫⁻ x, F n x ∂μ) ∧
    Tendsto (fun n => ∫⁻ x, F n x ∂μ) atTop (𝓝 (∫⁻ x, ⨆ n, F n x ∂μ))

def NonnegativeSeriesIntegral : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) (F : ℕ → α → ℝ≥0∞),
    (∀ n, AEMeasurable (F n) μ) →
    (∫⁻ x, ∑' n, F n x ∂μ) = ∑' n, ∫⁻ x, F n x ∂μ

def Fatou : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) (F : ℕ → α → ℝ≥0∞),
    (∀ n, AEMeasurable (F n) μ) →
    (∫⁻ x, liminf (fun n => F n x) atTop ∂μ) ≤ liminf (fun n => ∫⁻ x, F n x ∂μ) atTop

def RealIntegralParts : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) (f : α → ℝ), Integrable f μ →
    (∫ x, f x ∂μ) =
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (-f x) ∂μ).toReal

def ComplexIntegralParts : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) (f : α → ℂ), Integrable f μ →
    (∫ x, f x ∂μ) =
      (↑(∫ x, (f x).re ∂μ) : ℂ) + (↑(∫ x, (f x).im ∂μ) : ℂ) * Complex.I

def DominatedL1Convergence : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α)
    (E : Type v) [NormedAddCommGroup E] (F : ℕ → α → E) (f : α → E) (g : α → ℝ),
    (∀ n, AEStronglyMeasurable (F n) μ) → Integrable g μ →
    (∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ g x) →
    (∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
    (∀ n, Integrable (F n) μ) ∧ Integrable f μ ∧
      Tendsto (fun n => eLpNorm (F n - f) 1 μ) atTop (𝓝 0)

def FirstBorelCantelli : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) (E : ℕ → Set α),
    (∑' n, μ (E n)) < ∞ →
    μ (limsup E atTop) = 0 ∧ (∀ᵐ x ∂μ, {n | x ∈ E n}.Finite)

end Specs.OrdinaryV89.ApConvergence
