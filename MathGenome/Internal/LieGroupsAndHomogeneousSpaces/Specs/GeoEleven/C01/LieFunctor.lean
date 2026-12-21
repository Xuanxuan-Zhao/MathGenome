import Mathlib.Algebra.Lie.Prod
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie

open scoped ContDiff Manifold

namespace Specs.GeoEleven.LieFunctor

@[local instance]
private theorem lieGroup_minSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- A smooth homomorphism relates invariant fields via its identity differential. -/
def leftInvariantExtension_relatedType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H],
    ∀ (f : G →* H), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    ∀ v : GroupLieAlgebra 𝓘(ℝ, E) G,
    Fields.FieldsRelatedValue 𝓘(ℝ, E) 𝓘(ℝ, F) f
      (mulInvariantVectorField v)
      (mulInvariantVectorField (LieGroups.groupHomDifferentialValue f v))

/-- The differential at the identity is a real Lie algebra homomorphism. -/
def exists_lieHomDifferentialType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H],
    ∀ (f : G →* H), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    ∃ D : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, F) H,
      ∀ v, D v = LieGroups.groupHomDifferentialValue f v

/-- The differential of the identity homomorphism is the identity. -/
def groupHomDifferential_idType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    LieGroups.groupHomDifferentialValue (E := E) (F := E) (MonoidHom.id G) =
      ContinuousLinearMap.id ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)

/-- Identity differentials preserve composition of smooth homomorphisms. -/
def groupHomDifferential_compType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H]
    {P K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
    [ChartedSpace P K] [IsManifold 𝓘(ℝ, P) ∞ K] [LieGroup 𝓘(ℝ, P) ∞ K],
    ∀ (f : G →* H) (g : H →* K),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, P) ∞ g →
      LieGroups.groupHomDifferentialValue (E := E) (F := P) (g.comp f) =
        (LieGroups.groupHomDifferentialValue (E := F) (F := P) g).comp
          (LieGroups.groupHomDifferentialValue (E := E) (F := F) f)

/-- The differentials of a smooth isomorphism and its inverse give a Lie equivalence. -/
def exists_lieEquivDifferentialType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H],
    ∀ (f : G ≃* H), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f.symm →
      ∃ D : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, F) H,
        (∀ v, D v = LieGroups.groupHomDifferentialValue f.toMonoidHom v) ∧
        (∀ w, D.symm w = LieGroups.groupHomDifferentialValue f.symm.toMonoidHom w)

/-- The identity differentials of the two projections identify the product Lie algebra. -/
def exists_lieEquivProdType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H],
    letI : ChartedSpace (E × F) (G × H) := prodChartedSpace E G F H
    letI : LieGroup 𝓘(ℝ, E × F) ∞ (G × H) := by
      rw [modelWithCornersSelf_prod]
      exact Prod.instLieGroup (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F))
    ∃ D : GroupLieAlgebra 𝓘(ℝ, E × F) (G × H) ≃ₗ⁅ℝ⁆
        (GroupLieAlgebra 𝓘(ℝ, E) G × GroupLieAlgebra 𝓘(ℝ, F) H),
      ∀ v, D v =
        (LieGroups.groupHomDifferentialValue (MonoidHom.fst G H) v,
         LieGroups.groupHomDifferentialValue (MonoidHom.snd G H) v)

end Specs.GeoEleven.LieFunctor
