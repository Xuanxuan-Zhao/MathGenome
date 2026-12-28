import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.GenomeGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.GenomeTangent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieFunctor

open scoped Manifold ContDiff
open SmoothManifolds.ModelData GeoEleven.GenomeAtlas GeoEleven.GenomeTangent

namespace JointTopology.Bundles.BLieAtlas.Contracts

universe e f g h
-- The group and product comparisons keep the original topology on G.
def fromGenomeType := Specs.GeoEleven.GenomeGroup.fromGenomeType.{e,g}
def toGenomeType := Specs.GeoEleven.GenomeGroup.toGenomeType.{e,g}
def operationsType := Specs.GeoEleven.GenomeGroup.operationsType.{e,g}
def smoothHomType := Specs.GeoEleven.GenomeGroup.smoothHomType.{e,f,g,h}
def fibersType := Specs.GeoEleven.GenomeTangent.fiberComparisonType.{e,g}
def naturalityType := Specs.GeoEleven.GenomeTangent.naturalityType.{e,f,g}
def lieHomType := Specs.GeoEleven.LieFunctor.exists_lieHomDifferentialType.{e,f,g,h}

def translationsType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {n : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : Manifold n .euclidean G},
    Matches a S → ∀ g : G,
      IsSmooth S S (fun x => g * x) ∧ IsSmooth S S (fun x => x * g) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => g * x) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => x * g)

def bracketType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {n : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : Manifold n .euclidean G},
    Matches a S → ∀ (A : LieStructure S)
      (L : ∀ p : G, TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p),
      (∀ p, Evaluates p (L p)) →
      ∀ v w : GroupLieAlgebra 𝓘(ℝ, E) G,
        leftBracket S A (L 1 v) (L 1 w) = L 1 ⁅v, w⁆

universe u

def homDifferentialType : Prop :=
  ∀ {E F : Type*} {G H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [ChartedSpace E G] [ChartedSpace F H]
    [IsManifold 𝓘(ℝ, E) ∞ G] [IsManifold 𝓘(ℝ, F) ∞ H]
    {n m : ℕ} {a : E ≃L[ℝ] Euclidean n} {b : F ≃L[ℝ] Euclidean m}
    {S : Manifold n .euclidean G} {T : Manifold m .euclidean H},
    Matches a S → Matches b T →
    ∀ (L : ∀ p : G, TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p)
      (K : ∀ p : H, TangentSpace 𝓘(ℝ, F) p ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace T p),
    (∀ p, Evaluates p (L p)) → (∀ p, Evaluates p (K p)) →
    ∀ (f : G →* H), IsSmooth S T f →
    ∃ D : LieFiber S →ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace T (f 1),
      SmoothManifolds.DifferentialData.IsDifferential S T f 1 D ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) (1 : G),
        (Eq.rec (motive := fun y _ => SmoothManifolds.TangentData.TangentSpace T y)
          (D (L 1 v)) f.map_one) =
          K 1 (Specs.GeoEleven.LieGroups.groupHomDifferentialValue (E := E) (F := F) f v)

end JointTopology.Bundles.BLieAtlas.Contracts
