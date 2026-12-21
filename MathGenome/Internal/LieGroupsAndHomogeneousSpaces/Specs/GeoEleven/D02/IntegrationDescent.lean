import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverDefinitions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open scoped ContDiff Manifold

namespace Specs.GeoEleven.IntegrationDescent

open LieGroups

@[local instance]
private theorem lieGroup_minSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The unique integral of the pulled-back Lie map factors through the cover
precisely when it kills the covering kernel. An integral on the base is
equivalently a smooth homomorphism with that factorization. -/
def IntegrationCriterion
    {E G F H P C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [Group C] [TopologicalSpace C] [ChartedSpace P C] [LieGroup 𝓘(ℝ, P) ∞ C]
    (p : C →* G)
    (D : GroupLieAlgebra 𝓘(ℝ, P) C ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (A : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, F) H) : Prop :=
  ∃ u : SmoothGroupHomValue (E := P) (F := F) C H,
    (∀ v, groupHomDifferentialValue (E := P) (F := F) u.val v = A (D v)) ∧
    (∀ w : SmoothGroupHomValue (E := P) (F := F) C H,
      (∀ v, groupHomDifferentialValue (E := P) (F := F) w.val v = A (D v)) → w = u) ∧
    (∀ f : SmoothGroupHomValue (E := E) (F := F) G H,
      (∀ v, groupHomDifferentialValue (E := E) (F := F) f.val v = A v) ↔
        f.val.comp p = u.val) ∧
    (p.ker ≤ u.val.ker ↔
      ∃! f : SmoothGroupHomValue (E := E) (F := F) G H,
        ∀ v, groupHomDifferentialValue (E := E) (F := F) f.val v = A v)

/-- The criterion on a given smooth universal covering homomorphism. -/
def integrationDescentType : Prop :=
  ∀ {E G F H P C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [Group C] [TopologicalSpace C] [T2Space C] [SecondCountableTopology C]
    [ChartedSpace P C] [IsManifold 𝓘(ℝ, P) ∞ C] [LieGroup 𝓘(ℝ, P) ∞ C],
    ∀ (p : C →* G), GeoElevenSpecs.D02.BasedUniversalCover p (1 : C) (1 : G) →
      IsLocalDiffeomorph 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ p →
      ∀ (D : GroupLieAlgebra 𝓘(ℝ, P) C ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G),
        (∀ v, D v = groupHomDifferentialValue (E := P) (F := E) p v) →
        ∀ A : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, F) H,
          IntegrationCriterion (E := E) (F := F) (P := P) p D A

universe g

/-- For each connected source, the criterion can be realized by a universal
cover with its lifted Lie group structure and the covering differential. -/
def exists_universalCover_integrationDescentType : Prop :=
  ∀ {E : Type*} {G : Type g}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G]
    {F H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H],
    ∃ (C : Type g) (_ : TopologicalSpace C) (_ : T2Space C) (_ : SecondCountableTopology C)
      (_ : Group C) (_ : ChartedSpace E C)
      (_ : IsManifold 𝓘(ℝ, E) ∞ C) (_ : LieGroup 𝓘(ℝ, E) ∞ C) (p : C →* G),
      GeoElevenSpecs.D02.BasedUniversalCover p (1 : C) (1 : G) ∧
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p ∧
      ∃ D : GroupLieAlgebra 𝓘(ℝ, E) C ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G,
        (∀ v, D v = groupHomDifferentialValue (E := E) (F := E) p v) ∧
        ∀ A : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, F) H,
          IntegrationCriterion (E := E) (F := F) (P := E) p D A

/-- A simply connected source has no obstruction to integration. -/
def existsUnique_integration_of_simplyConnectedType : Prop :=
  ∀ {E G F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [SimplyConnectedSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H],
    ∀ A : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, F) H,
      ∃! f : SmoothGroupHomValue (E := E) (F := F) G H,
        ∀ v, groupHomDifferentialValue (E := E) (F := F) f.val v = A v

end Specs.GeoEleven.IntegrationDescent
