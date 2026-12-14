import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0106
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ExponentialJacobi

set_option autoImplicit false

namespace Geo0701.C0106

open P202.Geometry
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.ExponentialData P202.MetricData
open Set

universe u

theorem family_exists : Specs.Geo0701.C0106.familyExists.{u} :=
  ExponentialNormalCoordinates.family_exists

theorem domain_open : Specs.Geo0701.C0106.domainOpen.{u} :=
  ExponentialNormalCoordinates.domain_open

theorem zero_section : Specs.Geo0701.C0106.zeroSection.{u} :=
  ExponentialNormalCoordinates.zero_section

theorem fiber_star_shaped : Specs.Geo0701.C0106.fiberStarShaped.{u} :=
  ExponentialNormalCoordinates.fiber_star_shaped

theorem smooth : Specs.Geo0701.C0106.smooth.{u} :=
  ExponentialNormalCoordinates.smooth

theorem derivative_zero : Specs.Geo0701.C0106.derivativeZero.{u} :=
  ExponentialNormalCoordinates.derivative_zero

theorem orthonormal_exists : Specs.Geo0701.C0106.orthonormalExists.{u} :=
  ExponentialNormalCoordinates.orthonormal_exists

theorem normal_chart_exists : Specs.Geo0701.C0106.normalChartExists.{u} :=
  ExponentialNormalCoordinates.normal_chart_exists

theorem normal_chart_identities : Specs.Geo0701.C0106.normalChartIdentities.{u} :=
  ExponentialNormalCoordinates.normal_chart_identities

theorem radial_identity : Specs.Geo0701.C0106.radialIdentity.{u} := by
  intro n M _ S C F hF p v t
  have hrad := ExponentialNormalCoordinates.radial_identity S C F hF p v t
  refine ⟨⟨fun ht => (hrad ht).1, ?_⟩, fun ht => (hrad ht).2⟩
  intro ht
  by_cases ht0 : t = 0
  · subst t
    exact (hF ⟨p, v⟩).1
  obtain ⟨J, hJ, hmax⟩ := GeodesicIVP.maximal_affine S C ⟨p, v⟩
    (F.interval ⟨p, v⟩) (F.curve ⟨p, v⟩) (hF ⟨p, v⟩) t 0 ht0 (hF ⟨p, v⟩).1
  have hinitial : affineCurve S (F.curve ⟨p, v⟩) t 0 0 = (⟨p, t • v⟩ : Phase S) := by
    change (⟨(F.curve ⟨p, v⟩ (t * 0 + 0)).1, t • (F.curve ⟨p, v⟩ (t * 0 + 0)).2⟩ :
      Phase S) = _
    rw [mul_zero, add_zero, (hF ⟨p, v⟩).2.1]
  rw [hinitial] at hmax
  have hinterval := (GeodesicIVP.maximal_unique S C ⟨p, t • v⟩
    (F.interval ⟨p, t • v⟩) J (F.curve ⟨p, t • v⟩)
    (affineCurve S (F.curve ⟨p, v⟩) t 0) (hF ⟨p, t • v⟩) hmax).1
  change 1 ∈ (F.interval ⟨p, t • v⟩).carrier at ht
  rw [hinterval, hJ] at ht
  simpa only [affineDomain, mem_ofPred_eq, mul_one, add_zero] using ht

theorem differential_coordinates : Specs.Geo0701.C0106.differentialCoordinates.{u} :=
  ExponentialJacobi.differential_coordinates

theorem differential_matrix : Specs.Geo0701.C0106.differentialMatrix.{u} := by
  intro n M _ S C F hF p v hv e d he hd hp hq
  dsimp only
  intro i j
  let E := (tangentStructure S).fiberCoordinates.equiv e he p hp
  have hcoord := differential_coordinates S C F hF p v hv e d he hd hp hq
    (E.symm (Pi.single j 1))
  simpa only [E, LinearEquiv.apply_symm_apply] using congrFun hcoord i

theorem differential_eq_gauss : Specs.Geo0701.C0106.differentialEqGauss.{u} := by
  intro n M _ S C F hF p v hv e d he hd hp hq
  apply LinearMap.ext
  intro w
  apply ((tangentStructure S).fiberCoordinates.equiv d hd (fiberExponential F p v) hq).injective
  rw [differential_coordinates S C F hF p v hv e d he hd hp hq w]
  simp only [P202.GaussData.fiberDifferential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe, LinearEquiv.apply_symm_apply]

theorem fiber_differential_zero : Specs.Geo0701.C0106.fiberDifferentialZero.{u} := by
  intro n M _ S C F hF p h w
  let e := P202.ExponentialJacobiData.selectedChart S p
  have hq : fiberExponential F p 0 ∈ e.val.source := by
    rw [h]
    exact e.property.2
  apply ((tangentStructure S).fiberCoordinates.equiv e.val e.property.1 p e.property.2).injective
  rw [ExponentialJacobi.coordinates_cast h e.val e.property.1 hq e.property.2]
  have hzero := (zero_section S C F hF p).1
  have hcoord := differential_coordinates S C F hF p 0 hzero e.val e.val
    e.property.1 e.property.1 e.property.2 hq w
  have hderiv := ExponentialJacobi.differential_zero S C F hF p e.val e.property.1 e.property.2
  dsimp only at hcoord hderiv
  simpa only [map_zero, hderiv.fderiv, ContinuousLinearMap.id_apply] using hcoord

end Geo0701.C0106
