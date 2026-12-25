import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_TriangleTurns
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.LocalGaussBonnet

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators CompactlySupported
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData P202.GeodesicData
open P202Specs.PlanarRegionTopology
open P202Specs.ChartRegionStokes (chartTarget PositiveChart)

namespace JointGeometry.Triangle
universe u
namespace Expected

/-- The disk Gauss–Bonnet identity for a chart triangle with geodesic sides.
The measure represents the intrinsic Riemannian density integral. -/
def triangleGaussBonnet : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (T : CurvatureTensor S), RepresentsCurvature C T →
    ∀ (o : SmoothManifolds.OrientationData.Orientation S)
      (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val),
    PositiveChart (P202.VolumeData.cotangentBundle S) o c hc →
    ∀ (v : Fin 3 → Plane), 0 < det (v 1 - v 0) (v 2 - v 0) →
    let D := convexHull ℝ (range v)
    D ⊆ chartTarget c →
    ∀ κ : ℝ, (∀ x ∈ D, P202Specs.LocalGaussBonnet.gaussianCurvature g T
      (P202Specs.LocalGaussBonnet.chartPoint c x) = κ) →
    (∀ (i : Fin 3) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
      ∃ (I : D13Unified.OpenTimeInterval) (γ : ℝ → Phase S) (φ : ℝ → ℝ),
        IsGeodesicOn S C I.carrier γ ∧ ContDiffAt ℝ 1 φ t ∧
        deriv φ t ≠ 0 ∧ φ t ∈ I.carrier ∧
        (fun s => (γ (φ s)).1) =ᶠ[𝓝 t]
          (fun s => P202Specs.LocalGaussBonnet.chartPoint c (side v i s))) →
    letI : MeasurableSpace M := borel M
    let F := P202Specs.LocalGaussBonnet.chartPoint c
    ∃ μ : Measure M, μ.Regular ∧
      (∀ B : Set M, IsCompact B → μ B < ⊤) ∧
      (∀ f : C_c(M, ℝ), (∫ p, f p ∂μ) = P202.VolumeData.integral g f) ∧
      μ (F '' D) < ⊤ ∧ μ (F '' frontier D) = 0 ∧
      μ (F '' interior D) = μ (F '' D) ∧
      κ * (μ (F '' D)).toReal +
        ∑ i : Fin 3, (Real.pi -
          tangentRayAngle g c hc (v (finRotate 3 i))
            (v i - v (finRotate 3 i)) (v (finRotate 3 (finRotate 3 i)) - v (finRotate 3 i))) =
        2 * Real.pi

end Expected
end JointGeometry.Triangle
