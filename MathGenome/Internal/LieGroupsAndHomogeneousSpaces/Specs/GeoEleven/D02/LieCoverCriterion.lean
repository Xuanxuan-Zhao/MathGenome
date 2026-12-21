import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Covering.Basic

open scoped ContDiff Manifold

namespace Specs.GeoEleven.LieCoverCriterion

/-- An invertible identity differential makes a smooth homomorphism onto a connected
target a covering local diffeomorphism. The kernel is discrete, and it is central
when the source is connected. -/
def lieCoverCriterionType : Prop :=
  ∀ {E F L G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace F G] [IsManifold 𝓘(ℝ, F) ∞ G] [LieGroup 𝓘(ℝ, F) ∞ G]
    [ConnectedSpace G] (f : L →* G),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    Function.Bijective (LieGroups.groupHomDifferentialValue (E := E) (F := F) f) →
    Function.Surjective f ∧ IsCoveringMap f ∧
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f ∧ DiscreteTopology f.ker ∧
      (ConnectedSpace L → f.ker ≤ Subgroup.center L)

end Specs.GeoEleven.LieCoverCriterion
