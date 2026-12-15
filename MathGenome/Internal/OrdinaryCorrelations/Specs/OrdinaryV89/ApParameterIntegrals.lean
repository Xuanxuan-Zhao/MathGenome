import Mathlib.Analysis.Complex.CauchyIntegral

open Complex Filter MeasureTheory Metric Set

namespace OrdinaryV89.ApParameterIntegralsSpec

/-- On each compact subset one integrable function bounds all parameter values,
outside a single null set for that compact subset. -/
def LocallyDominated {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (U : Set ℂ) (f : ℂ → X → ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ U →
    ∃ M : X → ℝ, Integrable M μ ∧ ∀ᵐ x ∂μ, ∀ z ∈ K, ‖f z x‖ ≤ M x

/-- Exchange of the parameter integral and the circle integral. The continuous
weight allows both the unweighted circle integral and the Cauchy kernels. -/
def circleIntegralCommutes : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set ℂ} {f : ℂ → X → ℂ},
    IsOpen U → (∀ x, DifferentiableOn ℂ (fun z ↦ f z x) U) →
    (∀ z ∈ U, Measurable (f z)) → LocallyDominated μ U f →
    ∀ {a : ℂ} {r : ℝ}, 0 < r → closedBall a r ⊆ U →
    ∀ {k : ℂ → ℂ}, ContinuousOn k (sphere a r) →
      CircleIntegrable (fun w ↦ k w * ∫ x, f w x ∂μ) a r ∧
      Integrable (fun x ↦ ∮ w in C(a, r), k w * f w x) μ ∧
      (∮ w in C(a, r), k w * ∫ x, f w x ∂μ) =
        ∫ x, (∮ w in C(a, r), k w * f w x) ∂μ

/-- The parameter integral exists at every point of the domain and is holomorphic. -/
def holomorphicIntegral : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set ℂ} {f : ℂ → X → ℂ},
    IsOpen U → (∀ x, DifferentiableOn ℂ (fun z ↦ f z x) U) →
    (∀ z ∈ U, Measurable (f z)) → LocallyDominated μ U f →
    (∀ z ∈ U, Integrable (f z) μ) ∧
    DifferentiableOn ℂ (fun z ↦ ∫ x, f z x ∂μ) U

/-- Every complex derivative is obtained by integrating the corresponding
derivative of the holomorphic integrand. -/
def iteratedDerivIntegral : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set ℂ} {f : ℂ → X → ℂ},
    IsOpen U → (∀ x, DifferentiableOn ℂ (fun z ↦ f z x) U) →
    (∀ z ∈ U, Measurable (f z)) → LocallyDominated μ U f →
    ∀ (n : ℕ) (z : ℂ), z ∈ U →
      Integrable (fun x ↦ iteratedDeriv n (fun w ↦ f w x) z) μ ∧
      iteratedDeriv n (fun w ↦ ∫ x, f w x ∂μ) z =
        ∫ x, iteratedDeriv n (fun w ↦ f w x) z ∂μ

end OrdinaryV89.ApParameterIntegralsSpec
