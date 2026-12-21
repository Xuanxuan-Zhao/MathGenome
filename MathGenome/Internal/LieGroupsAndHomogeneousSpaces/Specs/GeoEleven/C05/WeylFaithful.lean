import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.WeylDefs

open scoped ContDiff Manifold

set_option linter.overlappingInstances false

namespace Specs.GeoEleven.WeylFaithful

open TorusDefs WeylDefs

/-- The normalizer of a closed subgroup is closed. -/
def normalizer_isClosedType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (T : Subgroup G), IsClosed (T : Set G) →
      IsClosed (Subgroup.normalizer (T : Set G) : Set G)

/-- The descended conjugation action of the Weyl group on a maximal torus is faithful. -/
def weylTorusAction_injectiveType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    {T : Subgroup G} (hT : IsMaximalTorusValue T),
    Function.Injective (weylTorusActionValue hT.1)

/-- Differentiation of conjugation defines a linear action for the embedded Lie group structure. -/
def weylLieDifferential_action_of_embeddingType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {T : Subgroup G} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F T] [IsManifold 𝓘(ℝ, F) ∞ T] [LieGroup 𝓘(ℝ, F) ∞ T],
    _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (T.subtype : T → G) →
    ∀ (hT : IsTorusValue T),
      weylLieDifferentialValue (F := F) hT 1 = ContinuousLinearMap.id ℝ _ ∧
      ∀ w z : WeylGroupValue T,
        weylLieDifferentialValue (F := F) hT (w * z) =
          (weylLieDifferentialValue (F := F) hT w).comp
            (weylLieDifferentialValue (F := F) hT z)

/-- For the embedded torus Lie group structure the identity differential
of the descended action is faithful. -/
def weylLieDifferential_injectiveType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    {T : Subgroup G} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F T] [IsManifold 𝓘(ℝ, F) ∞ T] [LieGroup 𝓘(ℝ, F) ∞ T],
    _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (T.subtype : T → G) →
    ∀ (hT : IsMaximalTorusValue T),
      Function.Injective (weylLieDifferentialValue (F := F) hT.1)

/-- A maximal torus in a compact connected Lie group has finite Weyl group. -/
def weylGroup_finiteType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    {T : Subgroup G}, IsMaximalTorusValue T → Finite (WeylGroupValue T)

end Specs.GeoEleven.WeylFaithful
