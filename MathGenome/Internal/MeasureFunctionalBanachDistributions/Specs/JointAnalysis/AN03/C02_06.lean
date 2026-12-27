import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C02_04
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch06.DominatedConvergence

open Filter MeasureTheory
open scoped Topology ENNReal
universe u

namespace Specs.JointAnalysis.AN03.C02_06

/-- Integrability of all terms, the limit and the errors, convergence of the
nonnegative error integrals and the scalar integrals, and real L¹ convergence. -/
def conclusions {X : Type u} {𝕜 : Type} [MeasurableSpace X] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) (F : ℕ → X → 𝕜) (f : X → 𝕜) : Prop :=
  Specs.D11.Ch06.DominatedConvergence.convergenceConclusions μ F f ∧
    Tendsto (fun n => ∫ x, ‖F n x - f x‖ ∂μ) atTop (𝓝 0)

def dominated_convergence : Prop :=
  ∀ {X : Type u} {𝕜 : Type} [MeasurableSpace X] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) (F : ℕ → X → 𝕜)
    (f : X → 𝕜) (g : X → ℝ),
    (∀ n, Measurable (F n)) → Measurable f →
    (∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
    C02_04.scalarIntegrable_value μ g →
    (∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ g x) → conclusions μ F f

def bounded_convergence : Prop :=
  ∀ {X : Type u} {𝕜 : Type} [MeasurableSpace X] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) (F : ℕ → X → 𝕜)
    (f : X → 𝕜) (M : ℝ),
    μ Set.univ < ∞ → (∀ n, Measurable (F n)) → Measurable f →
    (∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
    (∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ M) → conclusions μ F f

end Specs.JointAnalysis.AN03.C02_06
