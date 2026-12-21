import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.GroupLocalPaths

set_option linter.overlappingInstances false

/-- A finite cover by translated exponential balls, with a subordinate smooth
partition of unity and jointly smooth paths from the identity to the variable
point of each chart. The time coordinate is extended constantly past both ends
of the unit interval, with stationary collars of common positive width. -/
def existsLocalPathsType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    ∃ (n : ℕ) (U : Fin n → Set G) (center : Fin n → G) (r : ℝ)
      (γ : Fin n → ℝ × G → G) (ρ : SmoothPartitionOfUnity (Fin n) 𝓘(ℝ, E) G)
      (ε : ℝ),
      0 < r ∧ 0 < ε ∧ ε < 1 / 2 ∧ (⋃ j, U j) = univ ∧ ρ.IsSubordinate U ∧
      ∀ j, IsOpen (U j) ∧
        U j = (fun X : E => center j * Exponential.expValue (G := G) X) ''
          Metric.ball 0 r ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (γ j) (univ ×ˢ U j) ∧
        ∀ g ∈ U j, (∀ t ≤ ε, γ j (t, g) = 1) ∧ (∀ t ≥ 1 - ε, γ j (t, g) = g)

end Specs.GeoEleven.GroupLocalPaths
