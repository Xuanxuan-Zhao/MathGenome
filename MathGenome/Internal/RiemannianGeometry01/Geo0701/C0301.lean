import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0301
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.HopfRinow
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CutCriterion

set_option autoImplicit false

namespace Geo0701.C0301

open P202.Geometry
open P202.CompletenessData P202.CompleteExponentialData

universe u

theorem hopfRinow : Geo0701Specs.C0301.hopfRinowType.{u} := by
  intro n M t _ S g C hC
  have h := HopfRinow.hopf_rinow S g C hC
  refine ⟨h.1, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro hc
    obtain ⟨p⟩ := (inferInstance : Nonempty M)
    have hcompact := h.2.1.mp hc p
    obtain ⟨d, htop, hd, _⟩ := hc
    exact ⟨d, htop, hd, (HopfRinow.closedBoundedCompact_iff g p d htop hd).mp hcompact⟩
  · rintro ⟨d, htop, hd, hcompact⟩
    exact h.2.1.mpr fun p =>
      (HopfRinow.closedBoundedCompact_iff g p d htop hd).mpr hcompact
  · intro hc
    obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists S C
    exact ⟨F, hF, h.2.2.1 hc F hF⟩
  · intro F hF p hp
    exact (h.2.2.2 F hF p hp).1

theorem boundedIff : Geo0701Specs.C0301.boundedIffType.{u} := by
  intro n M t S g d _ hd p K
  simpa only [hd] using
    @CompleteExponentialMinimizers.bounded_iff_distance_bound M d p K

theorem minimizingInitialVectorExists :
    Geo0701Specs.C0301.minimizingInitialVectorExistsType.{u} := by
  intro n M t _ S g C hC hc F hF p q
  exact CutCriterion.minimizing_initial_vector_exists g C hC hc F hF p q

end Geo0701.C0301
