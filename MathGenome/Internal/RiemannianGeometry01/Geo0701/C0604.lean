import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0604
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.VolumeFirstVariation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LeviCivita

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Topology CompactlySupported

namespace Geo0701.C0604

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.DensityIntegrationData
  P202.MetricData P202.VolumeVariationData
open P202.Geometry.VolumeFirstVariation
open P202.Geometry

universe u

/-- The first variation of induced volume, including its pointwise density
formula and the local volume change for compactly supported variations. -/
theorem firstVariation : Specs.Geo0701.C0604.firstVariationType.{u} := by
  intro n m a b M N _ _ S T Q h
  obtain ⟨g, hg⟩ := induced_metrics_exists Q h
  obtain ⟨C, hC, _⟩ := LeviCivita.exists_unique (g 0)
  obtain ⟨K, hK, _⟩ := LeviCivita.exists_unique h
  obtain ⟨B, hB⟩ := second_form_exists (g 0) h (Q.map 0) (initialImmersion Q)
    (fun p v w => (hg 0 Q.zero_mem p v w).symm) C K hC hK
  obtain ⟨W, ξ, hdec⟩ := variation_decomposition Q h
  obtain ⟨bnd⟩ := DivergenceGreen.boundary_geometry_exists (g 0)
  refine ⟨g, C, K, B, W, ξ, bnd, hg, hC, hK, hB, hdec,
    local_density Q h g hg C K hC hK B hB W ξ hdec, ?_, ?_⟩
  · intro inst
    exact compact_first_variation Q h g hg C K hC hK B hB W ξ hdec bnd
  · intro hQ
    refine ⟨?_, supported_first_variation Q h g hg hQ C K hC hK B hB W ξ hdec bnd⟩
    let := S.topologicalManifold.hausdorff
    obtain ⟨L, hL, hmap⟩ := hQ
    refine ⟨L, hL, ?_⟩
    filter_upwards [hmap, density_difference_compact Q h g hg ⟨L, hL, hmap⟩] with s hs hρ
    refine ⟨hs.1, hρ.choose, hρ.choose_spec, ?_, ?_⟩
    · intro p hp
      rw [hρ.choose_spec]
      apply sub_eq_zero.mpr
      apply density_eq_of_pairing_eq
      intro v w
      rw [hg s hs.1 p v w, hg 0 Q.zero_mem p v w]
      apply pullback_pairing_congr (initialImmersion Q).smooth h _ _
        ((Q.immersion s hs.1).isDifferential p) ((initialImmersion Q).isDifferential p)
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hp] with q hq
      exact hs.2 q hq
    · delta localVolumeChange
      rw [dite_eq_left hρ]

end Geo0701.C0604
