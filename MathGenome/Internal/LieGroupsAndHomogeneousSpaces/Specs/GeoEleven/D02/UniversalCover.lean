import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LiftedGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieFunctor
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open scoped ContDiff Manifold

namespace GeoElevenSpecs.D02

@[local instance]
private theorem lieGroup_minSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The smooth structure on the given covering space, with its identity differential
and the discrete central kernel of the covering homomorphism. -/
def Expected.exists_universalCoverLieGroup : Prop :=
  ∀ {E G C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G] [TopologicalSpace C] (p : C → G) (e : C),
    BasedUniversalCover p e 1 →
    T2Space C ∧ SecondCountableTopology C ∧
    ∃ (law : Group C) (charts : ChartedSpace E C),
      IsLiftedGroupLaw p e law ∧
      (letI := law
       letI := charts
       IsManifold 𝓘(ℝ, E) ∞ C ∧
       ∃ (_ : LieGroup 𝓘(ℝ, E) ∞ C) (f : C →* G),
         (f : C → G) = p ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p ∧
         DiscreteTopology f.ker ∧ f.ker ≤ Subgroup.center C ∧
         ∃ D : GroupLieAlgebra 𝓘(ℝ, E) C ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G,
           ∀ v, D v = Specs.GeoEleven.LieGroups.groupHomDifferentialValue f v)

/-- The based topological group law is unique, and the identity compares any two
smooth structures making the projection locally diffeomorphic. -/
def Expected.unique_universalCoverLieGroup : Prop :=
  ∀ {E G C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G] [TopologicalSpace C] (p : C → G) (e : C),
    BasedUniversalCover p e 1 →
    ∀ (law₁ law₂ : Group C) (charts₁ charts₂ : ChartedSpace E C),
      IsLiftedGroupLaw p e law₁ → IsLiftedGroupLaw p e law₂ →
      (letI := charts₁; IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p) →
      (letI := charts₂; IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p) →
      law₁ = law₂ ∧ _root_.GeoEleven.SameSmoothStructure
        𝓘(ℝ, E) 𝓘(ℝ, E) C charts₁ charts₂

end GeoElevenSpecs.D02
