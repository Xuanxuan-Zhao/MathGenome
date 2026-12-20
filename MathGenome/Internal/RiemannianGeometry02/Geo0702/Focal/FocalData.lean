import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalData

set_option autoImplicit false

noncomputable section

namespace Geo0702.Focal.FocalData

abbrev EmbeddedSubmanifold := @Specs.Geo0702.Focal.FocalData.EmbeddedSubmanifold
abbrev normalBundle := @Specs.Geo0702.Focal.FocalData.normalBundle
abbrev normalConnection := @Specs.Geo0702.Focal.FocalData.normalConnection
abbrev NormalVector := @Specs.Geo0702.Focal.FocalData.NormalVector
abbrev normalPhase := @Specs.Geo0702.Focal.FocalData.normalPhase
abbrev normalExponentialDomain := @Specs.Geo0702.Focal.FocalData.normalExponentialDomain
abbrev normalExponential := @Specs.Geo0702.Focal.FocalData.normalExponential
abbrev initialTangent := @Specs.Geo0702.Focal.FocalData.initialTangent
abbrev transverseNormal := @Specs.Geo0702.Focal.FocalData.transverseNormal
abbrev NormalSegment := @Specs.Geo0702.Focal.FocalData.NormalSegment
abbrev ambientCurvature := @Specs.Geo0702.Focal.FocalData.ambientCurvature

namespace NormalSegment

abbrev initialFiber := @Specs.Geo0702.Focal.FocalData.NormalSegment.initialFiber
abbrev initialValue := @Specs.Geo0702.Focal.FocalData.NormalSegment.initialValue
abbrev initialProjection := @Specs.Geo0702.Focal.FocalData.NormalSegment.initialProjection
abbrev radialPerpendicular := @Specs.Geo0702.Focal.FocalData.NormalSegment.radialPerpendicular
abbrev normalFields := @Specs.Geo0702.Focal.FocalData.NormalSegment.normalFields
abbrev IsNormalJacobiJet := @Specs.Geo0702.Focal.FocalData.NormalSegment.IsNormalJacobiJet
abbrev IsNormalJacobi := @Specs.Geo0702.Focal.FocalData.NormalSegment.IsNormalJacobi
abbrev IsFocalAt := @Specs.Geo0702.Focal.FocalData.NormalSegment.IsFocalAt
abbrev admissibleFields := @Specs.Geo0702.Focal.FocalData.NormalSegment.admissibleFields
abbrev focalIndexForm := @Specs.Geo0702.Focal.FocalData.NormalSegment.focalIndexForm
open SmoothManifolds.AtlasData P202.MetricData

universe u

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
  {D : EmbeddedSubmanifold S T f g h} {b : ℝ} (c : NormalSegment D b)

theorem mem_normalFields_iff (J : c.segment.Field) :
    J ∈ normalFields c ↔
      (∀ t, pairing h (c.segment.phase t).1 (c.segment.phase t).2 (J t) = 0) ∧
        initialValue c J ∈ initialTangent D c.point := by
  simp only [normalFields, Specs.Geo0702.Focal.FocalData.NormalSegment.normalFields,
    Specs.Geo0702.Focal.FocalData.NormalSegment.radialPerpendicular, Submodule.mem_inf,
    Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, LinearMap.proj_apply]

theorem focalIndexForm_apply (U V : admissibleFields c) :
    focalIndexForm c U V =
      Specs.Geo0702.Index.IndexData.indexIntegral h (ambientCurvature D)
        c.segment U.val.val V.val.val -
      pairing g c.point
        (D.geometry.shape c.point c.normal (initialProjection c U.val.val))
        (initialProjection c V.val.val) := rfl

end NormalSegment

end Geo0702.Focal.FocalData
