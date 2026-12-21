import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.CosetProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SubmersionSections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.CosetTopology

open Function Set Topology
open scoped ContDiff Manifold

namespace Specs.GeoEleven.HomogeneousSpace

open _root_.GeoEleven

/-- The left-coset space with its quotient topology admits a smooth submersion
structure modeled on a complement to the tangent algebra of the subgroup. -/
def exists_homogeneousSpaceType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G), IsClosed (H : Set G) →
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
    ∃ A B : Submodule ℝ E,
      (A : Set E) = ClosedDirections.directionsValue H ∧ IsCompl A B ∧
      ∃ c : ChartedSpace B (G ⧸ H),
        letI := c
        IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H) ∧
        Surjective (QuotientGroup.mk : G → G ⧸ H) ∧
        SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ H)

/-- Smooth local sections exist through each representative in a quotient fiber. -/
def cosetLocalSectionType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (H : Subgroup G) [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
    [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)],
    SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) (QuotientGroup.mk : G → G ⧸ H) →
    ∀ x : G, ∃ (V : Set (G ⧸ H)) (s : G ⧸ H → G),
      IsOpen V ∧ (x : G ⧸ H) ∈ V ∧ ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ s V ∧
      s (x : G ⧸ H) = x ∧ ∀ y ∈ V, (s y : G ⧸ H) = y

/-- Smooth fiber-constant maps descend uniquely to the smooth quotient. -/
def cosetDescendType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (H : Subgroup G) [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
    {K P : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [ChartedSpace K P]
    [IsManifold 𝓘(ℝ, K) ∞ P]
    [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)],
    SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) (QuotientGroup.mk : G → G ⧸ H) →
    ∀ f : G → P, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, K) ∞ f →
      (∀ x y : G, (x : G ⧸ H) = (y : G ⧸ H) → f x = f y) →
      ∃! g : G ⧸ H → P, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, K) ∞ g ∧ g ∘ QuotientGroup.mk = f

/-- The identity compares any two smooth structures making the same projection
a submersion, including structures presented on different model spaces. -/
def cosetSmoothStructureUniqueType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (H : Subgroup G) [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (c : ChartedSpace F (G ⧸ H)) (d : ChartedSpace K (G ⧸ H)),
    (letI := c
     IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H) ∧
       SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) (QuotientGroup.mk : G → G ⧸ H)) →
    (letI := d
     IsManifold 𝓘(ℝ, K) ∞ (G ⧸ H) ∧
       SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, K) (QuotientGroup.mk : G → G ⧸ H)) →
    SameSmoothStructure 𝓘(ℝ, F) 𝓘(ℝ, K) (G ⧸ H) c d

end Specs.GeoEleven.HomogeneousSpace
