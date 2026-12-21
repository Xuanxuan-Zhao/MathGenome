import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedSubgroup
import Mathlib.LinearAlgebra.Projection

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.CosetProduct

open _root_.GeoEleven

/-- The exponential product identifies the entire product of a small open ball
with the subgroup with its open saturation in the ambient group. -/
def ProductProperty {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G) (A B : Submodule ℝ E) [ChartedSpace A H] : Prop :=
  let f : B × H → G := fun p => Exponential.expValue (p.1 : E) * (p.2 : G)
  ∃ r : ℝ, 0 < r ∧
    ∃ d : PartialDiffeomorph (𝓘(ℝ, B).prod 𝓘(ℝ, A)) 𝓘(ℝ, E) (B × H) G ∞,
      d.source = Metric.ball (0 : B) r ×ˢ (univ : Set H) ∧
      d.target = {g | ∃ v ∈ Metric.ball (0 : B) r, ∃ h : H, g = f (v, h)} ∧
      EqOn f d d.source

/-- Use a single embedded Lie structure on the closed subgroup for all choices
of the complement of its Lie algebra. -/
def exists_cosetProductType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (H : Subgroup G), IsClosed (H : Set G) →
      ∃ A : Submodule ℝ E,
        (A : Set E) = ClosedDirections.directionsValue H ∧
        ∃ c : ChartedSpace A H,
          letI := c
          ∃ (m : IsManifold 𝓘(ℝ, A) ∞ H) (l : LieGroup 𝓘(ℝ, A) ∞ H),
            letI := m
            letI := l
            SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (H.subtype : H → G) ∧
            (∃ e : A ≃ₗ[ℝ] A, ∀ v : A,
              (e v : E) = LieGroups.groupHomDifferentialValue H.subtype v) ∧
            ∀ B : Submodule ℝ E, IsCompl A B → ProductProperty H A B

end Specs.GeoEleven.CosetProduct
