import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0210
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Geo0701.JointCutContinuity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PointwiseInjectivity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.InjectivityContinuous
import MathGenome.Internal.RiemannianGeometry01.Geo0701.Klingenberg
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ShortestClosed
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0103
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0201
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import MathGenome.Internal.RiemannianGeometry01.Geo0701.GeodesicSegments

set_option autoImplicit false

namespace Geo0701.C0210

open Set
open scoped ENNReal
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.CompleteExponentialData P202.SecondVariationData
open Geo0701Specs.InjectivityRadius
open _root_.Specs.Geo0701.C0210

universe u

theorem geometry_exists : geometryExists.{u} := by
  intro n M _ _ S g hc
  obtain ⟨C, hC, _⟩ := C0103.exists_unique g
  obtain ⟨R, hR, _⟩ := C0201.curvature_and_commutators.{u}.2.1 C
  obtain ⟨F, hF⟩ := C0105.family_exists S C
  exact ⟨C, R, F, hC, hR, hF,
    P202.Geometry.HopfRinow.full_exponential_of_geodesicallyComplete C
      ((P202.Geometry.HopfRinow.hopf_rinow S g C hC).1.mp hc) F hF⟩

theorem geometry_unique : geometryUnique.{u} := by
  intro n M _ S g C D R T F G hC hD hR hT hF hG
  obtain ⟨C₀, _, hC₀⟩ := C0103.exists_unique g
  have hCD := (hC₀ C hC).trans (hC₀ D hD).symm
  subst D
  obtain ⟨R₀, _, hR₀⟩ := C0201.curvature_and_commutators.{u}.2.1 C
  exact ⟨rfl, (hR₀ R hR).trans (hR₀ T hT).symm,
    fun w => C0105.maximal_unique S C w _ _ _ _ (hF w) (hG w)⟩

theorem fixed_center : fixedCenter.{u} :=
  ⟨C0210Fixed.minimizing_interval, C0210Fixed.finite_cut, C0210Fixed.interior,
    C0210Fixed.cut_time_continuous, C0210Fixed.polar_diffeomorphism,
    C0210Fixed.polar_radius, C0210Fixed.distance_regular⟩

theorem joint_and_pointwise : jointAndPointwise.{u} :=
  ⟨jointCut_pos, jointCut_continuous, PointwiseInjectivity.diffeo_ball_iff_le_cut_time,
    PointwiseInjectivity.inj_at_minimum, InjectivityRadius.injAt_continuous⟩

theorem affine_conversion : affineConversion.{u} :=
  ⟨GeodesicSegments.affine_iff_extension, GeodesicSegments.piecewise_representative,
    GeodesicSegments.piecewise_length⟩

theorem affine_minimizers : affineMinimizers.{u} := by
  intro n M _ _ S g hc C hC F hF p q
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨hinj, hmaps, hinjOn, hsurj⟩ := C0210Fixed.minimizing_segments S g hc C hC F hF p q
  refine ⟨hinj, ?_, hinjOn, ?_⟩
  · intro w hw
    obtain ⟨I, α, γ, hdom, hα, htrace, h0, h1, hmin, hγ⟩ := hmaps hw
    refine ⟨γ, (GeodesicSegments.affine_iff_extension C γ h01).mpr
      ⟨I, α, hdom, hα, ?_⟩, h0, h1, hmin, hγ⟩
    intro t ht
    apply Sigma.ext (htrace ht).symm
    have htangent := P202.Geometry.IndexLemma.segmentTangent_eq_phase C I α hα h01 hdom ht
    rw [← htangent]
    exact P202.Geometry.GeodesicCriticalityCorners.segmentVelocity_heq_of_eqOn
      (F := fun z => (α z.2).1) (G := fun z => γ z.2) h01 ht htrace.symm
  · rintro f ⟨γ, hgeod, h0, h1, hmin, hγ⟩
    obtain ⟨I, α, hdom, hα, hphase⟩ :=
      (GeodesicSegments.affine_iff_extension C γ h01).mp hgeod
    have htrace : EqOn γ (fun t => (α t).1) (Icc 0 1) :=
      fun _ ht => (congrArg Sigma.fst (hphase ht)).symm
    exact hsurj ⟨I, α, γ, hdom, hα, htrace, h0, h1, hmin, hγ⟩

theorem compact_formula : compactFormula.{u} := by
  intro n M _ _ _ S g hn C hC R hR F hF
  have hc : LengthMetricComplete g := by
    obtain ⟨d, htop, hdist⟩ := P202.Geometry.CompleteExponentialMinimizers.lengthDistance_metric g
    have hcompact : @CompactSpace M d.toUniformSpace.toTopologicalSpace := by
      rw [htop]
      infer_instance
    exact ⟨d, htop, hdist, @complete_of_compact M d.toUniformSpace hcompact⟩
  have hcontinuous := InjectivityRadius.injAt_continuous S g hn hc C hC F hF
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcontinuous.continuousOn
  have hle (q : M) : injAtValue g F p ≤ injAtValue g F q := hp (mem_univ q)
  have heq : injValue g F = injAtValue g F p :=
    le_antisymm (iInf_le _ p) (le_iInf hle)
  refine ⟨heq.symm ▸ (PointwiseInjectivity.inj_at_minimum S g hn hc C hC F hF p).1, ?_,
    Klingenberg.formula S g hn C hC R hR F hF⟩
  rw [heq]
  exact ⟨⟨p, rfl⟩, fun _ ⟨q, hq⟩ => hq ▸ hle q⟩

theorem strict_realization : strictRealization.{u} := by
  intro n M _ _ _ S g hn C hC R hR F hF hlt
  obtain ⟨hell, P, q, _, hlen⟩ := Klingenberg.realized_of_lt_conj S g hn C hC R hR F hF hlt
  have hfinite : Geo0701.Specs.ClosedGeodesics.ell g C < ⊤ :=
    hlen ▸ ENNReal.ofReal_lt_top
  obtain ⟨L, r, hr, hsmooth, hlength, _⟩ := ShortestClosed.exists_shortest S g hn C hC hfinite
  exact ⟨hell, L, r, hr, hsmooth, hlength⟩

theorem shortest_realization : shortestRealization.{u} :=
  ShortestClosed.exists_shortest

end Geo0701.C0210
