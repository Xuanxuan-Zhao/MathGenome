import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.Products
import Mathlib.Topology.Algebra.Module.Equiv.Prod

open Set
open scoped Manifold ContDiff
open SmoothManifolds ModelData AtlasData MapData ProductData

namespace GeoEleven.GenomeAtlas

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace N]
  {n m : ℕ}

/-- Identify the full-space subtype with the original normed model. -/
def modelHomeomorph (a : E ≃L[ℝ] Euclidean n) : E ≃ₜ ModelSpace n .euclidean :=
  a.toHomeomorph.trans (Homeomorph.Set.univ (Euclidean n)).symm

/-- Coordinate transport on actual charts, including their inverses and domains. -/
def chart (a : E ≃L[ℝ] Euclidean n) (c : OpenPartialHomeomorph M E) :
    ModelChart n .euclidean M :=
  c.transHomeomorph (modelHomeomorph a)

/-- A comparison keeps the original topology and matches all maximal charts. -/
def Matches [ChartedSpace E M] (a : E ≃L[ℝ] Euclidean n)
    (S : AtlasData.SmoothManifold n .euclidean M) : Prop :=
  S.smoothStructure.val = chart a '' IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M

end GeoEleven.GenomeAtlas

namespace Specs.GeoEleven.GenomeAtlas

open _root_.GeoEleven.GenomeAtlas

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace N]
  {n m : ℕ}

def coordinatesType : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    Nonempty (E ≃L[ℝ] Euclidean (Module.finrank ℝ E))

def toGenomeType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ} (a : E ≃L[ℝ] Euclidean n),
    ∃ S : AtlasData.SmoothManifold n .euclidean M, Matches a S

def fromGenomeType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] {n : ℕ} (a : E ≃L[ℝ] Euclidean n)
    (S : AtlasData.SmoothManifold n .euclidean M),
    ∃ c : ChartedSpace E M,
      letI := c
      IsManifold 𝓘(ℝ, E) ∞ M ∧ Matches a S

/-- MathGenome uses a single smooth neighborhood for the coordinate germ. -/
def smoothAtType : Prop :=
  ∀ {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M]
    [IsManifold 𝓘(ℝ, F) ∞ N] {n m : ℕ}
    {a : E ≃L[ℝ] Euclidean n} {b : F ≃L[ℝ] Euclidean m}
    {S : AtlasData.SmoothManifold n .euclidean M}
    {T : AtlasData.SmoothManifold m .euclidean N},
    Matches a S → Matches b T → ∀ (f : M → N) (x : M),
    (∃ s : Set M, IsOpen s ∧ x ∈ s ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f s) ↔
      ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f x

def smoothMapsType : Prop :=
  ∀ {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M]
    [IsManifold 𝓘(ℝ, F) ∞ N] {n m : ℕ}
    {a : E ≃L[ℝ] Euclidean n} {b : F ≃L[ℝ] Euclidean m}
    {S : AtlasData.SmoothManifold n .euclidean M}
    {T : AtlasData.SmoothManifold m .euclidean N},
    Matches a S → Matches b T → ∀ f : M → N,
    (ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f ↔ IsSmoothMap S T f) ∧
    ∀ s : Set M, IsOpen s →
      (ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f s ↔
        ManifoldSmoothOn S.smoothStructure.val T.smoothStructure.val f s)

def mathlibRoundTripType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [t : TopologicalSpace M] (c d : ChartedSpace E M)
    [@IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ M t c]
    [@IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ M t d]
    {n : ℕ} (a : E ≃L[ℝ] Euclidean n) (S : AtlasData.SmoothManifold n .euclidean M),
    @Matches E M _ _ t n c a S → @Matches E M _ _ t n d a S →
    @IsManifold.maximalAtlas ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ M t c =
      @IsManifold.maximalAtlas ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ M t d ∧
    _root_.GeoEleven.SameSmoothStructure 𝓘(ℝ, E) 𝓘(ℝ, E) M c d

def genomeRoundTripType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} (a : E ≃L[ℝ] Euclidean n) (S T : AtlasData.SmoothManifold n .euclidean M),
    Matches a S → Matches a T →
    S.smoothStructure.val = T.smoothStructure.val ∧
    ∃ e : MapData.Diffeomorph S.smoothStructure.val T.smoothStructure.val,
      ∀ x, e.toEquiv x = x

def productType : Prop :=
  ∀ {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] {n m : ℕ}
    {a : E ≃L[ℝ] Euclidean n} {b : F ≃L[ℝ] Euclidean m}
    {S : AtlasData.SmoothManifold n .euclidean M}
    {T : AtlasData.SmoothManifold m .euclidean N},
    Matches a S → Matches b T →
    ∀ C : ProductCoordinates n .euclidean m .euclidean .euclidean,
    letI : ChartedSpace (E × F) (M × N) := prodChartedSpace E M F N
    ∃ P : AtlasData.SmoothManifold (n + m) .euclidean (M × N),
      P.topologicalManifold.atlas = productAtlas C S.smoothStructure.val T.smoothStructure.val ∧
      P.smoothStructure.val = maximalExtension ⊤ P.topologicalManifold.atlas ∧
      Matches ((a.prodCongr b).trans C.linearEquiv) P

def restrictionType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : AtlasData.SmoothManifold n .euclidean M},
    Matches a S → ∀ s : TopologicalSpace.Opens M,
    ∃ R : AtlasData.SmoothManifold n .euclidean s,
      R.topologicalManifold.atlas = openSubsetAtlas S.smoothStructure.val s.carrier s.isOpen ∧
      R.smoothStructure.val = maximalExtension ⊤ R.topologicalManifold.atlas ∧
      Matches a R

end Specs.GeoEleven.GenomeAtlas
