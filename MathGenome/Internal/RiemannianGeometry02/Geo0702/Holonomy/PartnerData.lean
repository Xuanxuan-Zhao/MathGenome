import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Geodesics
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PartnerData

set_option autoImplicit false

noncomputable section

namespace Geo0702

open Set
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData
open Specs.Geo0702.Holonomy.PartnerData
open Specs.Geo0702.Core.TransportData (fiberCastValue)

universe u v

abbrev TangentIsometry := @Specs.Geo0702.Holonomy.PartnerData.TangentIsometry

namespace TangentIsometry

abbrev refl := @Specs.Geo0702.Holonomy.PartnerData.TangentIsometry.refl
abbrev symm := @Specs.Geo0702.Holonomy.PartnerData.TangentIsometry.symm
abbrev trans := @Specs.Geo0702.Holonomy.PartnerData.TangentIsometry.trans
abbrev reindex := @Specs.Geo0702.Holonomy.PartnerData.TangentIsometry.reindex

theorem reindex_apply {n m : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T} {p p' : M} {q q' : N}
    (A : TangentIsometry g h p q) (hp : p = p') (hq : q = q') (X : TangentSpace S p') :
    (reindex A hp hq).val X = fiberCast hq (A.val (fiberCast hp.symm X)) := by
  subst p'
  subst q'
  rfl

end TangentIsometry

namespace GeodesicSegment

abbrev toPiecewiseC1Curve := @segmentCurveValue
abbrev parallelTransport := @segmentTransportValue

theorem toPiecewiseC1Curve_apply {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)} {a b : ℝ}
    (γ : GeodesicSegment C a b) (t : Icc a b) :
    toPiecewiseC1Curve γ t = (γ.phase t).1 :=
  segmentCurve_apply γ t

theorem parallelTransport_apply : SegmentTransportApply.{u} := by
  intro n M _ S g a b γ s t X
  unfold segmentTransportValue
  rw [TangentIsometry.reindex_apply]
  rfl

end GeodesicSegment

namespace BrokenGeodesic

abbrev prefixTransport := @prefixTransportValue
abbrev breakVelocity := @breakVelocityValue

end BrokenGeodesic

abbrev transportedIsometry := @transportedIsometryValue
abbrev IsGeodesicPartner := @Specs.Geo0702.Holonomy.PartnerData.IsGeodesicPartner
abbrev IsAttainablePair := @Attainable
abbrev riemannianCurvature := @riemannianCurvatureValue
abbrev AttainableCurvatureAgreement := @Specs.Geo0702.Holonomy.PartnerData.AttainableCurvatureAgreement

theorem riemannianCurvature_spec : RiemannianCurvatureSpec.{u} := by
  intro n M _ S g
  exact Classical.choose_spec
    (Geo0701.C0201.curvature_and_commutators.{u}.2.1 (leviCivitaConnection g)).exists

/-- Both empty paths, at a common time, realize the initial pair. -/
theorem attainable_initial : AttainableInitial.{u, v} := by
  intro n m M N _ _ S T g h p q I
  let γ := emptyBrokenGeodesic (leviCivitaConnection g) 0 p
  let δ := emptyBrokenGeodesic (leviCivitaConnection h) 0 q
  refine ⟨γ, δ, ⟨rfl, rfl, rfl, fun _ => rfl, fun i => i.elim0⟩, rfl, rfl, ?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro X
  rfl

end Geo0702
