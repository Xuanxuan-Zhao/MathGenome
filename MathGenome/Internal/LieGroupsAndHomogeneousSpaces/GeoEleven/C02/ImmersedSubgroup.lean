import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ImmersedSubgroup

open scoped ContDiff Manifold

set_option linter.overlappingInstances false

namespace GeoEleven

/-- An injective immersion of real Lie groups given by a smooth homomorphism. -/
abbrev ImmersedSubgroup := @Specs.GeoEleven.ImmersedSubgroup.Inclusion

namespace ImmersedSubgroup

variable {E L F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
  [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace F G] [IsManifold 𝓘(ℝ, F) ∞ G] [LieGroup 𝓘(ℝ, F) ∞ G]

/-- The linear image of the differential of the inclusion at the identity. -/
noncomputable def algebraImage (S : ImmersedSubgroup E L F G) :
    Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, F) G) :=
  (groupHomDifferential (E := E) (F := F) S.inclusion).toLinearMap.range

/-- The Lie algebra of an immersed subgroup, realized inside the ambient Lie algebra. -/
noncomputable def lieAlgebra (S : ImmersedSubgroup E L F G) :
    LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, F) G) :=
  (lieHomDifferential (E := E) (F := F) S.inclusion S.smooth).range

@[simp]
theorem lieAlgebra_toSubmodule (S : ImmersedSubgroup E L F G) :
    S.lieAlgebra.toSubmodule = S.algebraImage :=
  rfl

theorem algebraImage_lie_mem (S : ImmersedSubgroup E L F G)
    {x y : GroupLieAlgebra 𝓘(ℝ, F) G}
    (hx : x ∈ S.algebraImage) (hy : y ∈ S.algebraImage) :
    ⁅x, y⁆ ∈ S.algebraImage :=
  S.lieAlgebra.lie_mem hx hy

/-- An immersed subgroup is embedded if its inclusion is a topological embedding. -/
def isEmbedded (S : ImmersedSubgroup E L F G) : Prop :=
  Topology.IsEmbedding S.inclusion

variable {P K : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
  [ChartedSpace P K] [IsManifold 𝓘(ℝ, P) ∞ K] [LieGroup 𝓘(ℝ, P) ∞ K]

/-- Equality as immersed subgroups via a smooth isomorphism commuting with the inclusions. -/
def sameOver (S : ImmersedSubgroup E L F G) (T : ImmersedSubgroup P K F G) : Prop :=
  ∃ φ : SmoothGroupIso (E := E) (F := P) L K,
    T.inclusion.comp φ.val.toMonoidHom = S.inclusion

end ImmersedSubgroup

end GeoEleven
