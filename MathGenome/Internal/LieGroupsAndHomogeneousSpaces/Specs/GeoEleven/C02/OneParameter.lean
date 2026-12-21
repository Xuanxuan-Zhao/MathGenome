import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LeftInvariant
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.SmoothFlows

open Set
open scoped Manifold ContDiff
open SmoothManifolds.MaximalFlowData

namespace Specs.GeoEleven.OneParameter

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)

/-- A smooth homomorphism from the additive real line with specified initial velocity. -/
def HasInitialVelocity (v : TangentSpace I (1 : G)) (γ : ℝ → G) : Prop :=
  ContMDiff R I ∞ γ ∧ γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
    mfderiv R I γ 0 (1 : ℝ) = v

end

/-- Every maximal curve of a smooth left-invariant field is global. Its curve
through the identity is a smooth homomorphism and gives the whole flow. -/
def maximal_leftInvariantType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (X : ∀ g : G, TangentSpace 𝓘(ℝ, E) g),
      Fields.SmoothFieldValue 𝓘(ℝ, E) X → LeftInvariant.IsLeftInvariantValue X →
      ∀ F : CurveFamily G, SmoothFlows.MaximalFamily X F →
        (∀ g, (F.interval g).carrier = univ) ∧
        HasInitialVelocity (X 1) (F.curve 1) ∧
        (∀ (g : G) (t : ℝ), F.curve g t = g * F.curve 1 t)

/-- The left-invariant extension of every identity tangent vector is complete. -/
def completeType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ v : TangentSpace 𝓘(ℝ, E) (1 : G),
      Fields.CompleteFieldValue 𝓘(ℝ, E)
        (fun g => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (LieGroups.leftTranslationValue g) 1 v)

/-- Every smooth homomorphism with the given velocity solves the invariant ODE. -/
def homomorphism_integralCurveType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (v : TangentSpace 𝓘(ℝ, E) (1 : G)) (γ : ℝ → G), HasInitialVelocity v γ →
      Fields.IntegralCurveValue 𝓘(ℝ, E) γ
        (fun g => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (LieGroups.leftTranslationValue g) 1 v)

/-- Every identity tangent vector specifies exactly one smooth one-parameter subgroup. -/
def existsUniqueType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ v : TangentSpace 𝓘(ℝ, E) (1 : G),
      ∃! γ : ℝ → G, HasInitialVelocity v γ

end Specs.GeoEleven.OneParameter
