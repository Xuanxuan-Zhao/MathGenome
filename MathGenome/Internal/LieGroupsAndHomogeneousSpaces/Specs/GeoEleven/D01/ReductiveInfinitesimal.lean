import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductiveDefs

open scoped ContDiff Manifold

namespace Specs.GeoEleven.ReductiveInfinitesimal

open ReductiveDefs

set_option linter.overlappingInstances false


/-- Infinitesimal stability of a chosen complement gives stability under the identity
component of the subgroup with its inherited topology. -/
def adjointPreservesComplementType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (H : Subgroup G), IsClosed (H : Set G) →
    ∀ (m : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)), IsCompl (subgroupLieSubmoduleValue (E := E) H) m →
    (∀ (X Y : GroupLieAlgebra 𝓘(ℝ, E) G), X ∈ subgroupLieSubmoduleValue (E := E) H → Y ∈ m → ⁅X, Y⁆ ∈ m) →
    ∀ h : H, h ∈ connectedComponent (1 : H) →
      m.map (Adjoint.adjointLinearValue (E := E) (h : G)).toLinearMap = m

/-- A positive definite symmetric bilinear form on the reductive complement is
fixed by the identity component exactly when the infinitesimal action is
skew-adjoint. The projection writes that action as an operator on the complement. -/
def invariantInnerProductIdentityComponent_iffType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ {H : Subgroup G} (P : ReductivePresentationValue (E := E) H)
      (B : LinearMap.BilinForm ℝ P.m), B.IsSymm → (∀ x, x ≠ 0 → 0 < B x x) → (
      (∀ h : H, h ∈ connectedComponent (1 : H) → ∀ x y : P.m,
        B (adjointOnComplementValue P h x) (adjointOnComplementValue P h y) = B x y) ↔
      (∀ (X : subgroupLieSubmoduleValue (E := E) H) (x y : P.m),
        B (projMValue P ⁅(X : GroupLieAlgebra 𝓘(ℝ, E) G), (x : GroupLieAlgebra 𝓘(ℝ, E) G)⁆) y +
          B x (projMValue P ⁅(X : GroupLieAlgebra 𝓘(ℝ, E) G), (y : GroupLieAlgebra 𝓘(ℝ, E) G)⁆) = 0))

end Specs.GeoEleven.ReductiveInfinitesimal
