import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The reciprocal-density passage to the limit used in D03.06. -/

open MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace Specs.Geo05.MReciprocalLimit

universe u

/-- The error of replacing the reciprocal power by a bounded continuous test.
The same statement applies to either coordinate by taking its continuous projection. -/
def Estimate : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
  ∀ (m : ProbabilityMeasure X) (q : ProbabilityMeasure (X × X))
    (c : C(X × X, X)) (p : ℝ), 0 < p → p < 1 →
    ∀ (f : X → ℝ), Measurable f → (∀ x, 0 ≤ f x) → Integrable f m.toMeasure →
    q.toMeasure.map c = m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x)) →
    ∀ (r : X → ℝ), r =ᵐ[q.toMeasure.map c] (fun x ↦ f x ^ (p - 1)) →
    ∀ (φ : (X × X) →ᵇ ℝ) (g : X →ᵇ ℝ),
    Integrable (fun z ↦ φ z * r (c z)) q.toMeasure ∧
    |∫ z, φ z * (r (c z) - g (c z)) ∂q.toMeasure| ≤
      ‖φ‖ * ∫ x, |f x ^ p - g x * f x| ∂m.toMeasure

/-- The errors on the reference measure converge under convergence of the densities in L¹. -/
def ErrorConvergence : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
  ∀ (m : ProbabilityMeasure X) (p : ℝ), 0 < p → p < 1 →
    ∀ (f : ℕ → X → ℝ) (ρ : X → ℝ),
    (∀ k, Integrable (f k) m.toMeasure) → Integrable ρ m.toMeasure →
    (∀ k x, 0 ≤ f k x) → (∀ x, 0 ≤ ρ x) →
    Tendsto (fun k ↦ ∫ x, |f k x - ρ x| ∂m.toMeasure) atTop (𝓝 0) →
    ∀ g : X →ᵇ ℝ,
    Tendsto (fun k ↦ ∫ x, |f k x ^ p - g x * f k x| ∂m.toMeasure) atTop
      (𝓝 (∫ x, |ρ x ^ p - g x * ρ x| ∂m.toMeasure))

/-- Narrow convergence with an L¹-convergent coordinate density permits testing
against its reciprocal power. Versions are arbitrary on marginal null sets. -/
def Convergence : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
  ∀ (m : ProbabilityMeasure X) (qk : ℕ → ProbabilityMeasure (X × X))
    (q : ProbabilityMeasure (X × X)), Tendsto qk atTop (𝓝 q) →
    ∀ (c : C(X × X, X)) (p : ℝ), 0 < p → p < 1 →
    ∀ (f : ℕ → C(X, ℝ)) (ρ : X → ℝ),
    (∀ k x, 0 < f k x) → Measurable ρ → (∀ x, 0 ≤ ρ x) → Integrable ρ m.toMeasure →
    (∀ k, (qk k).toMeasure.map c =
      m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (f k x))) →
    q.toMeasure.map c = m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) →
    Tendsto (fun k ↦ ∫ x, |f k x - ρ x| ∂m.toMeasure) atTop (𝓝 0) →
    ∀ (rk : ℕ → X → ℝ) (r : X → ℝ),
    (∀ k, rk k =ᵐ[(qk k).toMeasure.map c] (fun x ↦ f k x ^ (p - 1))) →
    r =ᵐ[q.toMeasure.map c] (fun x ↦ ρ x ^ (p - 1)) →
    ∀ φ : (X × X) →ᵇ ℝ,
    (∀ k, Integrable (fun z ↦ φ z * rk k (c z)) (qk k).toMeasure) ∧
    Integrable (fun z ↦ φ z * r (c z)) q.toMeasure ∧
    Tendsto (fun k ↦ ∫ z, φ z * rk k (c z) ∂(qk k).toMeasure) atTop
      (𝓝 (∫ z, φ z * r (c z) ∂q.toMeasure))


end Specs.Geo05.MReciprocalLimit
