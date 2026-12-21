import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.GenomeGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeAtlas
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieGroups

open scoped Manifold ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.ProductData SmoothManifolds.LieBracketData

namespace GeoEleven.GenomeGroup

open Specs.GeoEleven.GenomeGroup
open GeoEleven.GenomeAtlas (Matches)

theorem operations : operationsType := by
  intro E G _ _ _ _ _ _ n a S hS C P hP
  let : ChartedSpace (E × E) (G × G) := prodChartedSpace E G E G
  have : IsManifold 𝓘(ℝ, E × E) ∞ (G × G) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod G G
  obtain ⟨Q, hQatlas, hQmax, hQ⟩ := GenomeAtlas.product hS hS C
  have hQproduct := hQmax.trans (congrArg (maximalExtension (⊤ : ℕ∞)) hQatlas)
  have hmatch : Matches ((a.prodCongr a).trans C.linearEquiv) P :=
    (hP.trans hQproduct.symm).trans hQ
  have hmul := (GenomeAtlas.smoothMaps hmatch hS (fun z : G × G => z.1 * z.2)).1
  rw [modelWithCornersSelf_prod] at hmul
  exact ⟨hmatch, hmul, (GenomeAtlas.smoothMaps hS hS (fun g : G => g⁻¹)).1⟩

theorem toGenome : toGenomeType := by
  intro E G _ _ _ _ _ _ _ _ _ _ n a
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := G) a
  obtain ⟨C⟩ := SmoothManifolds.exists_euclidean_productCoordinates n n
  obtain ⟨P, hPatlas, hPmax, _⟩ := GenomeAtlas.product hS hS C
  have hP := hPmax.trans (congrArg (maximalExtension (⊤ : ℕ∞)) hPatlas)
  obtain ⟨hmatch, hmul, hinv⟩ := operations hS C P hP
  let L : LieGroupStructure S :=
    { productCoordinates := C
      productManifold := P
      productAtlas := hP
      multiplication_smooth := hmul.mp (contMDiff_mul 𝓘(ℝ, E) ∞)
      inversion_smooth := hinv.mp (contMDiff_inv 𝓘(ℝ, E) ∞) }
  exact ⟨S, L, hS, hPatlas, hmatch⟩

theorem fromGenome : fromGenomeType := by
  intro E G _ _ _ _ _ n a S L
  obtain ⟨c, hM, hS⟩ := GenomeAtlas.fromGenome a S
  let := c
  let := hM
  obtain ⟨hmatch, hmul, hinv⟩ := operations hS L.productCoordinates L.productManifold L.productAtlas
  have hLie : LieGroup 𝓘(ℝ, E) ∞ G :=
    { toContMDiffMul := ⟨hmul.mpr L.multiplication_smooth⟩
      contMDiff_inv := hinv.mpr L.inversion_smooth }
  exact ⟨S.topologicalManifold.hausdorff, S.topologicalManifold.secondCountable,
    c, hM, hLie, hS, hmatch⟩

theorem smoothHom : smoothHomType := by
  intro E F G H _ _ _ _ _ _ _ _ _ _ _ _ n m a b S T hS hT f
  exact (GenomeAtlas.smoothMaps hS hT (f : G → H)).1

end GeoEleven.GenomeGroup
