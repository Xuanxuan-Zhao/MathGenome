import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_TriangleRegion
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.MetricBoundaryTurning
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GeodesicIVP

noncomputable section

open Set Filter
open scoped Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open P202.SurfaceBoundaryData
open P202Specs.PlanarRegionTopology P202Specs.PlaneTurning P202Specs.MetricBoundaryTurning

namespace JointGeometry.Triangle
universe u
variable {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}

/-- The ordinary metric angle between two rays taken into the tangent fiber
by the inverse chart differential. -/
def tangentRayAngle (g : RiemannianMetric S) (c : ModelChart 2 .euclidean M)
    (hc : c ∈ S.smoothStructure.val) (x u v : Plane) : ℝ := by
  let p := chartPoint c x
  letI := (metricCore g p).toNormedAddCommGroup
  letI := InnerProductSpace.ofCore (metricCore g p).toCore
  exact InnerProductGeometry.angle (chartVector c hc x u) (chartVector c hc x v)

namespace Expected

/-- At the terminal vertex of each side the exterior turn supplements the
metric angle between the two sides pointing from that vertex into the triangle. -/
def triangleCornerAngle : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    (g : RiemannianMetric S) (o : SmoothManifolds.OrientationData.Orientation S)
    (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val),
    P202Specs.ChartRegionStokes.PositiveChart (P202.VolumeData.cotangentBundle S) o c hc →
    ∀ (v : Fin 3 → Plane), 0 < det (v 1 - v 0) (v 2 - v 0) →
    ∀ {q : RegularJordanCurve}, q.trace ⊆ P202Specs.ChartRegionStokes.chartTarget c →
    ∀ (A : ArcPresentation q) (hA : A.count = 3),
    (∀ j, A.arc j = side v (j.cast hA)) →
    ∀ j : Fin A.count,
      let i := j.cast hA
      let k := finRotate 3 i
      metricCornerAngle g o c hc A j =
        Real.pi - tangentRayAngle g c hc (v k) (v i - v k) (v (finRotate 3 k) - v k)

/-- A regular reparametrization of an affine Levi-Civita geodesic has zero
curvature density. The germ formulation applies separately on each open
side of a triangle and allows either parameter direction. -/
def geodesicIntegrand_eq_zero : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (o : SmoothManifolds.OrientationData.Orientation S)
      (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val)
      {q : RegularJordanCurve}, q.trace ⊆ P202Specs.ChartRegionStokes.chartTarget c →
    ∀ (A : ArcPresentation q) (j : Fin A.count) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    ∀ (I : D13Unified.OpenTimeInterval) (γ : ℝ → Phase S),
      IsGeodesicOn S C I.carrier γ →
    ∀ φ : ℝ → ℝ, ContDiffAt ℝ 1 φ t → deriv φ t ≠ 0 → φ t ∈ I.carrier →
      (fun s => (γ (φ s)).1) =ᶠ[𝓝 t] surfaceArc c A j →
      geodesicIntegrand g C o c hc A j t = 0

end Expected
end JointGeometry.Triangle
