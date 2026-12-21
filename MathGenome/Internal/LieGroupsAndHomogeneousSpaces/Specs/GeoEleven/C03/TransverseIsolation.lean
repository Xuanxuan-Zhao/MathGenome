import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedDirections

open Filter Set
open scoped ContDiff Manifold Topology

namespace Specs.GeoEleven.TransverseIsolation


/-- A limit of normalized small logarithms of elements of a closed subgroup
is an exponential direction of that subgroup. The norm is the model norm
on the identity tangent fiber. -/
def mem_directions_of_tendsto_normalizedType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (H : Subgroup G), IsClosed (H : Set G) →
      ∀ (u : ℕ → GroupLieAlgebra 𝓘(ℝ, E) G)
        (v : GroupLieAlgebra 𝓘(ℝ, E) G),
        (∀ n, u n ≠ 0) → Tendsto u atTop (𝓝 0) →
        (∀ n, Exponential.expValue (u n) ∈ H) →
        Tendsto (fun n => ‖(show E from u n)‖⁻¹ • u n) atTop (𝓝 v) →
        v ∈ ClosedDirections.directionsValue H

/-- In every vector complement of the exponential directions, the exponential
takes values in the closed subgroup only at zero on a sufficiently small ball. -/
def exists_exp_mem_iff_eq_zeroType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (H : Subgroup G), IsClosed (H : Set G) →
      ∀ (L M : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)),
        (L : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) = ClosedDirections.directionsValue H → IsCompl L M →
        ∃ r : ℝ, 0 < r ∧
          ∀ v : GroupLieAlgebra 𝓘(ℝ, E) G, v ∈ M → ‖(show E from v)‖ < r →
            (Exponential.expValue v ∈ H ↔ v = 0)

end Specs.GeoEleven.TransverseIsolation
