import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Surface.SurfaceGeometry
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LocalGaussBonnet
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GlobalGaussBonnetLocalization
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SurfaceBoundaryGeometry

/-! Surface curvature and integration conventions used in C05.12 and C05.13. -/

set_option autoImplicit false
noncomputable section

namespace Geo0702.Surface.SurfaceGeometry

open Specs.Geo0702.Surface.SurfaceGeometry
open Set

universe u

abbrev gaussianCurvature := @P202Specs.GlobalGaussBonnet.gaussianCurvature
abbrev areaWeight := @P202Specs.LocalGaussBonnet.areaWeight
abbrev chartCurvatureIntegral := @P202Specs.LocalGaussBonnet.curvatureIntegral
abbrev chartBoundaryIntegral := @P202Specs.LocalGaussBonnet.geodesicIntegral
abbrev chartInteriorAngle := @P202Specs.LocalGaussBonnet.interiorAngle

/-- Signed exterior turn in the induced boundary direction. -/
def chartExteriorAngle : ChartInteriorAngleType.{u} :=
  fun g o c hc A s j => Real.pi - chartInteriorAngle g o c hc A s j

abbrev chartExteriorAngleSum := @P202Specs.LocalGaussBonnet.exteriorAngleSum

abbrev IsAreaMeasure := @P202Specs.GlobalGaussBonnet.IsAreaMeasure
abbrev totalCurvature := @P202Specs.GlobalGaussBonnet.totalCurvature
abbrev BoundaryPresentation := @P202Specs.GlobalGaussBonnet.BoundaryPresentation
abbrev BoundaryPresentation.curvatureIntegral :=
  @P202Specs.GlobalGaussBonnet.BoundaryPresentation.curvatureIntegral

abbrev rotation := @P202.SurfaceBoundaryData.rotation
abbrev PositiveBoundaryOrientation := @P202.SurfaceBoundaryData.PositiveBoundaryOrientation
abbrev geodesicCurvature := @P202.SurfaceBoundaryData.geodesicCurvature
abbrev inwardBoundaryCurvature := @P202.SurfaceBoundaryData.inwardBoundaryCurvature
abbrev areaDensity := @P202.SurfaceBoundaryData.areaDensity

/-- The Gram quotient is independent of the tangent basis. -/
theorem gaussianCurvature_eq_basis : GaussianCurvatureBasis.{u} :=
  @P202.GlobalGaussBonnet.gaussianCurvature_eq_basis

/-- The angle is measured in the sector locally occupied by the actual region. -/
theorem chartCorner_occupiedSector : ChartCornerSector.{u} := by
  intro M _ S g o c hc ho R hR s hs i A j
  let b := P202.SurfaceConnectionForm.chartOrthonormalFrame g c hc
  have hb := P202.SurfaceConnectionForm.chartOrthonormalFrame_properties g o c hc ho
  have hFrame := P202.LocalGaussBonnet.frameCoefficients_of_isChartFrame g o c hc b hb
  exact P202.MetricBoundaryTurning.occupiedSectorAngle g o c hc b hFrame R hR s hs i A j

theorem chartCorner_angles : ChartCornerAngles.{u} := by
  intro M _ S g o c hc ho R hR s hs i A j
  obtain ⟨hpos, hlt, _⟩ :=
    chartCorner_occupiedSector g o c hc ho R hR s hs i A j
  exact ⟨⟨hpos, hlt⟩, sub_neg, sub_eq_zero.trans eq_comm⟩

/-- A presentation of an empty boundary has no arcs, since each arc has
a nonempty parameter interval and its trace lies in the intrinsic boundary. -/
theorem boundaryIntegral_eq_zero_of_empty_boundary : BoundaryIntegralEmpty.{u} := by
  intro a M _ S g B C hBoundary
  have noArc (i : Fin B.count) : False := by
    have hleft : (B.arc i).left ∈ Icc (B.arc i).left (B.arc i).right :=
      ⟨le_rfl, (B.arc i).ordered.le⟩
    have hp : (B.arc i).curve (B.arc i).left ∈
        SmoothManifolds.BoundaryData.intrinsicBoundary S := by
      rw [B.covers]
      exact mem_iUnion.mpr ⟨i, mem_image_of_mem _ hleft⟩
    simp [hBoundary] at hp
  let : IsEmpty (Fin B.count) := ⟨noArc⟩
  simp [boundaryCurvatureIntegralValue,
    P202Specs.GlobalGaussBonnet.BoundaryPresentation.curvatureIntegral]

theorem rotation_eq_inwardNormal : RotationEqInwardNormal.{u} :=
  P202.Geometry.SurfaceBoundaryGeometry.boundary_rotation

theorem inwardBoundaryCurvature_reverse : InwardBoundaryCurvatureReverse.{u} :=
  P202.Geometry.SurfaceBoundaryGeometry.geometricBoundary_reversal

theorem areaDensity_compatible : AreaDensityCompatible.{u} :=
  P202.Geometry.SurfaceBoundaryGeometry.area_compatible

end Geo0702.Surface.SurfaceGeometry
