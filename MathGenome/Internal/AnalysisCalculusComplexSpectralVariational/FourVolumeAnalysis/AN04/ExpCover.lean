import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.ExpCover
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Surfaces
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch20.ModelCoverings
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringLifting

open D12Complex D12Complex.Surfaces D12Complex.Ch20.ModelCoverings Set

namespace FourVolumeAnalysis.AN04

theorem exp_logSheets : Specs.D12Complex.Ch20.ModelCoverings.exponential_sheets :=
  exponential_sheets

theorem exp_holomorphicCovering :
    HolomorphicCovering plane (planeDomain {z : ℂ | z ≠ 0} puncturedPlane_domain)
      expProjection := by
  constructor
  · exact (P202.Topology.coveringBridge ℂ PuncturedPlane expProjection).mpr
      ⟨Complex.isCoveringMap_exp, exponential_covering.1⟩
  intro w
  obtain ⟨r, L, hr, hn, _, _, _, hu, hp⟩ :=
    exp_logSheets (Complex.exp w) (Complex.exp_ne_zero w)
  have hw : w ∈ Complex.exp ⁻¹' Metric.ball (Complex.exp w) r :=
    Metric.mem_ball_self hr
  rw [← hu] at hw
  obtain ⟨k, hk⟩ := mem_iUnion.mp hw
  let e : ComplexChart ℂ :=
    ⟨OpenPartialHomeomorph.refl ℂ, univ_nonempty, isOpen_univ, isPreconnected_univ⟩
  let d := planeChart {z : ℂ | z ≠ 0} puncturedPlane_domain
  refine ⟨e, rfl, d, ?_, trivial, trivial, _, _, _, hk, ?_, ?_, hp k⟩
  · rw [planeDomain_atlas]
    exact Set.mem_singleton _
  · exact fun _ _ => ⟨trivial, trivial⟩
  · intro z hz
    exact d.val.map_source (x := ⟨z, hn z hz⟩) trivial

end FourVolumeAnalysis.AN04
