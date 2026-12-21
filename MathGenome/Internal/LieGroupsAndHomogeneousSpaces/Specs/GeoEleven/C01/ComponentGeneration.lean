import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Module.LocallyConvex

open Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Specs.GeoEleven.ComponentGeneration

/-- Mathlib's identity component using the topological group structure induced by smoothness. -/
abbrev component (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    Subgroup G :=
  @Subgroup.connectedComponentOfOne G _ _ (topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞)

def identityComponent_isOpenType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    IsOpen (component E G : Set G)

def identityComponent_normalType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    (component E G).Normal

/-- The component uses the restriction of the ambient atlas to its open carrier. -/
def identityComponent_openLieGroupType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ h : IsOpen (component E G : Set G),
      let V : Opens G := ⟨component E G, h⟩
      letI : ChartedSpace E (component E G) := V.instChartedSpace
      letI : SecondCountableTopology (component E G) :=
        Subtype.secondCountableTopology (component E G : Set G)
      LieGroups.RealLieGroupValue E (component E G) ∧
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ((component E G).subtype : component E G → G)

/-- An ambient identity neighborhood contained in the component generates it in the ambient group. -/
def closure_eq_identityComponentType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {U : Set G}, U ∈ 𝓝 (1 : G) → U ⊆ (component E G : Set G) →
    Subgroup.closure U = component E G

/-- A relative neighborhood generates the component internally and its image generates it in G. -/
def identityComponent_closure_eq_topType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {U : Set (component E G)}, U ∈ 𝓝 (1 : component E G) →
    Subgroup.closure U = ⊤ ∧
      Subgroup.closure ((component E G).subtype '' U) = component E G

def closure_eq_top_of_connectedLieGroupType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G] {U : Set G}, U ∈ 𝓝 (1 : G) → Subgroup.closure U = ⊤

def connectedLieGroup_subsingleton_of_finrank_zeroType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G], Module.finrank ℝ E = 0 → Subsingleton G

end Specs.GeoEleven.ComponentGeneration
