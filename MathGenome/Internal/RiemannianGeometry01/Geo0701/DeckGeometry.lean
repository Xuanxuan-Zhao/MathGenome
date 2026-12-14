import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.DeckGeometry
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0301
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0302
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0411
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0603
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.KillingHopf

set_option autoImplicit false

namespace Geo0701.DeckGeometry

open Specs.Geo0701.DeckGeometry
open P202.Geometry P202.NonpositiveJacobiData P202.CompletenessData
open P202.MetricData P202.CurvatureData

universe u

theorem liftedGeometry : liftedGeometryType.{u} := by
  intro n M E _ _ _ _ _ _hn S g C hC R hR hneg π hπ
  have hcomplete : LengthMetricComplete g := by
    obtain ⟨d, htop, hd⟩ := CompleteExponentialMinimizers.lengthDistance_metric g
    exact (C0301.hopfRinow S g C hC).2.1.mpr
      ⟨d, htop, hd, fun _ hclosed _ => hclosed.isCompact⟩
  have hnonpos : NonpositiveSectionalCurvature g R :=
    fun p v w hv => (hneg p v w hv).le
  obtain ⟨T, hAtlas, hp, _, hEuclidean⟩ :=
    (C0411.universal_cover S g C hC R hR hnonpos hcomplete).2 E π hπ
  obtain ⟨h, hi, hpair, hcomponents⟩ :=
    C0302.coveringComplete T S π hp g
      ((CoveringMetricCompleteness.connected_complete_iff g).mpr hcomplete)
  have hh := (CoveringMetricCompleteness.connected_complete_iff h).mp hcomponents
  obtain ⟨D, hD, _⟩ := LeviCivita.exists_unique h
  obtain ⟨Q, hQ, _⟩ := CurvatureAlgebra.tensor_exists_unique D
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists T D
  refine ⟨T, hAtlas, hEuclidean, hp, h, hi, hpair, hh, ?_, D, hD,
    (C0301.hopfRinow T h D hD).1.mp hh, Q, hQ, ?_, F, hF⟩
  · intro A
    exact KillingHopf.riemannianIsometry_of_homeomorph_over h h g hi hi A.val
      (congrFun A.property)
  · intro x v w hv
    obtain ⟨hw, hsec⟩ :=
      C0603.localIsometry_curvature h g D C hD hC Q R hQ hR π hi hp.2.1 x v w hv
    rw [hsec]
    exact hneg _ _ _ hw

end Geo0701.DeckGeometry
