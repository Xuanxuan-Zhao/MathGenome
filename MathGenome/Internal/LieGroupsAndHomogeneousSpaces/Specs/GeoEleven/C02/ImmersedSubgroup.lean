import Mathlib.Algebra.Lie.Subalgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieFunctor

open scoped ContDiff Manifold

set_option linter.overlappingInstances false

namespace Specs.GeoEleven.ImmersedSubgroup

universe e l f g p k

/-- An immersed inclusion from an intrinsic Lie group into an ambient Lie group.
The topology and charts of the source are independent of the inclusion. -/
structure Inclusion (E : Type e) (L : Type l) (F : Type f) (G : Type g)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace F G] [IsManifold 𝓘(ℝ, F) ∞ G] [LieGroup 𝓘(ℝ, F) ∞ G] where
  inclusion : L →* G
  injective : Function.Injective inclusion
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ inclusion
  injective_mfderiv : ∀ x : L, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) inclusion x)

set_option linter.checkUnivs false in
def immersedSubgroupType : Type _ :=
  ∀ (E : Type e) (L : Type l) (F : Type f) (G : Type g)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace F G] [IsManifold 𝓘(ℝ, F) ∞ G] [LieGroup 𝓘(ℝ, F) ∞ G],
    Type (max l g)

abbrev immersedSubgroupValue : immersedSubgroupType.{e, l, f, g} :=
  @Inclusion

private theorem lieGroup_minSmoothness {F : Type f} {G : Type g}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G] [TopologicalSpace G]
    [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G] :
    LieGroup 𝓘(ℝ, F) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

attribute [local instance] lieGroup_minSmoothness

set_option linter.checkUnivs false in
def algebraImageType : Type _ :=
  ∀ {E : Type e} {L : Type l} {F : Type f} {G : Type g}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace F G] [IsManifold 𝓘(ℝ, F) ∞ G] [LieGroup 𝓘(ℝ, F) ∞ G],
    Inclusion E L F G → Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, F) G)

/-- The underlying linear subspace of the immersed subgroup's Lie algebra. -/
noncomputable def algebraImageValue : algebraImageType := by
  intro E L F G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S
  exact (LieGroups.groupHomDifferentialValue (E := E) (F := F) S.inclusion).toLinearMap.range

/-- The image of the identity differential is a Lie subalgebra. -/
def algebraImage_lie_memType : Prop :=
  ∀ {E : Type e} {L : Type l} {F : Type f} {G : Type g}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace F G] [IsManifold 𝓘(ℝ, F) ∞ G] [LieGroup 𝓘(ℝ, F) ∞ G],
    ∀ (S : Inclusion E L F G) {x y : GroupLieAlgebra 𝓘(ℝ, F) G},
      x ∈ algebraImageValue S → y ∈ algebraImageValue S → ⁅x, y⁆ ∈ algebraImageValue S

set_option linter.checkUnivs false in
def isEmbeddedType : Type _ :=
  ∀ {E : Type e} {L : Type l} {F : Type f} {G : Type g}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace F G] [IsManifold 𝓘(ℝ, F) ∞ G] [LieGroup 𝓘(ℝ, F) ∞ G],
    Inclusion E L F G → Prop

def isEmbeddedValue : isEmbeddedType := by
  intro E L F G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S
  exact Topology.IsEmbedding S.inclusion

set_option linter.checkUnivs false in
def sameOverType : Type _ :=
  ∀ {E : Type e} {L : Type l} {F : Type f} {G : Type g}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace F G] [IsManifold 𝓘(ℝ, F) ∞ G] [LieGroup 𝓘(ℝ, F) ∞ G]
    {P : Type p} {K : Type k}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
    [ChartedSpace P K] [IsManifold 𝓘(ℝ, P) ∞ K] [LieGroup 𝓘(ℝ, P) ∞ K],
    Inclusion E L F G → Inclusion P K F G → Prop

/-- The two inclusions identify the same subgroup with its intrinsic smooth structure. -/
def sameOverValue : sameOverType := by
  intro E L F G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    P K _ _ _ _ _ _ _ _ _ _ S T
  exact ∃ φ : LieGroups.SmoothGroupIsoValue (E := E) (F := P) L K,
    T.inclusion.comp φ.val.toMonoidHom = S.inclusion

end Specs.GeoEleven.ImmersedSubgroup
