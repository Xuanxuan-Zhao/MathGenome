import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.GenomeAtlas
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.LieBracket

open scoped Manifold ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.ProductData SmoothManifolds.LieBracketData

namespace Specs.GeoEleven.GenomeGroup

open _root_.GeoEleven.GenomeAtlas

/-- A product manifold with the prescribed maximal atlas matches the product
charts and tests smoothness of the two group operations. -/
def operationsType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    {n : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean G},
    Matches a S →
    ∀ (C : ProductCoordinates n .euclidean n .euclidean .euclidean)
      (P : SmoothManifold (n + n) .euclidean (G × G)),
      P.smoothStructure.val =
        maximalExtension (⊤ : ℕ∞) (productAtlas C S.smoothStructure.val S.smoothStructure.val) →
      letI : ChartedSpace (E × E) (G × G) := prodChartedSpace E G E G
      Matches ((a.prodCongr a).trans C.linearEquiv) P ∧
      (ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : G × G => z.1 * z.2) ↔
        IsSmoothMap P S (fun z : G × G => z.1 * z.2)) ∧
      (ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun g : G => g⁻¹) ↔
        IsSmoothMap S S (fun g : G => g⁻¹))

/-- Construct the MathGenome atlas and Lie group data on the given group and topology. -/
def toGenomeType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {n : ℕ} (a : E ≃L[ℝ] Euclidean n),
    ∃ (S : SmoothManifold n .euclidean G) (L : LieGroupStructure S),
      Matches a S ∧
      L.productManifold.topologicalManifold.atlas =
        productAtlas L.productCoordinates S.smoothStructure.val S.smoothStructure.val ∧
      letI : ChartedSpace (E × E) (G × G) := prodChartedSpace E G E G
      Matches ((a.prodCongr a).trans L.productCoordinates.linearEquiv) L.productManifold

/-- Recover smooth charts and smooth group operations on the original group and topology. -/
def fromGenomeType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] {n : ℕ} (a : E ≃L[ℝ] Euclidean n)
    (S : SmoothManifold n .euclidean G) (L : LieGroupStructure S),
    T2Space G ∧ SecondCountableTopology G ∧
    ∃ c : ChartedSpace E G,
      letI := c
      IsManifold 𝓘(ℝ, E) ∞ G ∧ LieGroup 𝓘(ℝ, E) ∞ G ∧ Matches a S ∧
      letI : ChartedSpace (E × E) (G × G) := prodChartedSpace E G E G
      Matches ((a.prodCongr a).trans L.productCoordinates.linearEquiv) L.productManifold

/-- Both smoothness tests apply to the same underlying group homomorphism. -/
def smoothHomType : Prop :=
  ∀ {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [ChartedSpace E G] [ChartedSpace F H]
    [IsManifold 𝓘(ℝ, E) ∞ G] [IsManifold 𝓘(ℝ, F) ∞ H]
    {n m : ℕ} {a : E ≃L[ℝ] Euclidean n} {b : F ≃L[ℝ] Euclidean m}
    {S : SmoothManifold n .euclidean G} {T : SmoothManifold m .euclidean H},
    Matches a S → Matches b T → ∀ f : G →* H,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f ↔ IsSmoothMap S T f

end Specs.GeoEleven.GenomeGroup
