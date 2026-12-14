import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0107
import MathGenome.TopologyRiemannianGeometry.Topics.P202.Geometry

set_option autoImplicit false

namespace Geo0701.C0107

open P202.Geometry

universe u

theorem gauss_normal : Specs.Geo0701.C0107.gaussNormalType.{u} := by
  intro n M _ S g
  obtain ⟨C, hC, _⟩ := LeviCivita.exists_unique g
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists S C
  obtain ⟨hGauss, hRadial, hInverse, hConvex⟩ :=
    ConvexNormalNeighborhoods.gauss_normal.{u}
  refine ⟨C, F, hC, hF, hGauss S g C hC F hF, ?_,
    hInverse S g C F hF, ?_⟩
  · intro p
    obtain ⟨E, r₀, R, d, hE, hr₀, hrR, hd, hMin⟩ := hRadial S g C hC F hF p
    refine ⟨E, r₀, R, d, hE, hr₀, hrR, hd, ?_⟩
    intro v hv
    exact ⟨NormalMinimality.radial_segment_exists S g C hC F hF p E R d hd v
      (hv.trans hrR), (hMin v hv).2⟩
  · intro p O hO
    obtain ⟨V, hVO, hV, hpV⟩ := mem_nhds_iff.mp hO
    obtain ⟨U, hUV, hU⟩ := hConvex S g C hC p V hV hpV
    exact ⟨U, hUV.trans hVO, hU⟩

end Geo0701.C0107
