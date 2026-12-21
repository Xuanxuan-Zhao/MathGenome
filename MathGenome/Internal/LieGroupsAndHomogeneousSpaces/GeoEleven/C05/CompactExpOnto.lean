import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactExpOnto
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.BiInvariantGeometry
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HopfRinow

open Set
open scoped ContDiff Manifold

namespace GeoEleven.CompactExpOnto

open Specs.GeoEleven.CompactExpOnto (exp_surjectiveType)
open Specs.GeoEleven.Exponential (expValue)

theorem exp_surjective : exp_surjectiveType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ g
  let I := 𝓘(ℝ, E)
  have hcompact : CompactSpace G := inferInstance
  obtain ⟨m, hL, hR⟩ :=
    (C06.BiInvariantGeometry.biInvariantGeometry (E := E) (G := G)).1
      hcompact
  obtain ⟨C, hC, _⟩ := LeviCivitaBasic.existsUnique m
  obtain ⟨d, htop, hdist⟩ := LengthDistance.distance_metric m
  have hcomplete : Specs.GeoEleven.LengthDistance.completeDef m := by
    let _ : MetricSpace G := d
    have : @CompactSpace G d.toUniformSpace.toTopologicalSpace :=
      htop.symm ▸ hcompact
    exact ⟨d, htop, hdist, complete_of_compact⟩
  obtain ⟨γ, V, hgeo, hstart, hend, _⟩ :=
    HopfRinow.minimizingGeodesic m C hC hcomplete (1 : G) g
  let X : TangentSpace I (1 : G) := cast (congrArg (TangentSpace I) hstart) (V 0)
  have hphase : (⟨γ 0, V 0⟩ : TangentBundle I G) = ⟨1, X⟩ := by
    exact (Bundle.TotalSpace.mk_cast (F := E) hstart (V 0)).symm
  have htranslation : (fun x : G => 1 * x) = id := funext one_mul
  have hinitial : (show TangentSpace I (1 : G) from mfderiv I I (1 * ·) (1 : G) X) = X := by
    rw [htranslation, mfderiv_id]
    rfl
  obtain ⟨J, _, hmax⟩ :=
    C06.BiInvariantGeometry.maximalExponentialGeodesic m hL hR C hC (1 : G) X
  let K : D13Unified.OpenTimeInterval :=
    ⟨⟨univ, univ_nonempty, ordConnected_univ⟩, isOpen_univ⟩
  let q : ℝ → TangentBundle I G := fun t => ⟨γ t, V t⟩
  have hq : q 0 = ⟨1, mfderiv I I (1 * ·) (1 : G) X⟩ := by
    exact hphase.trans (congrArg
      (fun v : TangentSpace I (1 : G) => (⟨1, v⟩ : TangentBundle I G)) hinitial.symm)
  have heq := (hmax.2.2.2 K q (mem_univ 0) hq hgeo).2
  have hendpoint := congrArg (fun z : TangentBundle I G => z.proj) (heq (mem_univ 1))
  change (1 : G) * expValue ((1 : ℝ) • X) = γ 1 at hendpoint
  exact ⟨X, by simpa only [one_mul, one_smul, hend] using hendpoint⟩

end GeoEleven.CompactExpOnto
