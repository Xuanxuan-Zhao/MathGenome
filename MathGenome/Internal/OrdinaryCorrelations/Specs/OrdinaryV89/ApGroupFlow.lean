import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ExpDerivative

open scoped Manifold ContDiff

namespace OrdinaryV89.ApGroupFlowSpec

universe u v

section
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type v} [TopologicalSpace G] [ChartedSpace E G] [Group G]

/-- The exponential gives the smooth global flow of each left-invariant field.
The solution through any initial group element is unique. -/
def IsExponentialFlow (e : GroupLieAlgebra 𝓘(ℝ, E) G → G) : Prop :=
  e 0 = 1 ∧
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun X : E ↦ e X) ∧
  ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G,
    (∀ t s : ℝ, e ((t + s) • X) = e (t • X) * e (s • X)) ∧
    ∀ g : G, IsMIntegralCurve (fun t : ℝ ↦ g * e (t • X)) (mulInvariantVectorField X) ∧
      ∀ γ : ℝ → G, γ 0 = g → IsMIntegralCurve γ (mulInvariantVectorField X) →
        γ = fun t : ℝ ↦ g * e (t • X)

end

def globalFlowExpected : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type v} [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [Group G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∃! e : GroupLieAlgebra 𝓘(ℝ, E) G → G, IsExponentialFlow e

/-- Compatibility with the exponential selected in the LocalUniformity development,
including its defining radial ODE, uniqueness, group law and smoothness. -/
def nilpotentFlowExpected : Prop :=
  (∀ N : LocalUniformity.NilpotentLieGroup.{u, v}, IsExponentialFlow N.exp) ∧
  LocalUniformity.ExpDerivativeSpec.exponentialStatement.{u, v} ∧
  LocalUniformity.ExpDerivativeSpec.oneParameterStatement.{u, v} ∧
  LocalUniformity.ExpDerivativeSpec.smoothExponentialStatement.{u, v}

end OrdinaryV89.ApGroupFlowSpec
