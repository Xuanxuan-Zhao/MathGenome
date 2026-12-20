import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Surface.SurfaceGeometry

/-! C05.12 in the coordinates of a positive chart. The chart inverse sends the
planar carrier and parametrized boundary to the corresponding subsets of the surface. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Surface.C0512

open Set MeasureTheory
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
open _root_.SmoothManifolds.ModelData
open P202.MetricData P202.ConnectionData P202.CurvatureData P202.LeviCivitaData
open P202Specs.PlanarRegionTopology P202Specs.PlaneTurning
open P202Specs.ChartRegionStokes (PositiveChart chartTarget)
open P202Specs.EulerPoincare (HomologyFiniteType)
open P202Specs.MetricBoundaryTurning (IsOccupiedSectorAngle)
open Specs.Geo0702.Surface.SurfaceGeometry

universe u

variable {M : Type u} [TopologicalSpace M]
variable {S : SmoothManifold 2 .euclidean M}

def chartSum (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (T : CurvatureTensor S) (o : SmoothManifolds.OrientationData.Orientation S)
    (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val)
    (R : PlanarRegion) (A : ∀ i, ArcPresentation (R.curve i))
    (s : Fin R.boundaryCount → ℝ) : ℝ :=
  chartCurvatureIntegralValue g T c hc R + chartBoundaryIntegralValue g C o c hc R A s +
    chartExteriorAngleSumValue g o c hc R A s

def ChartIntegrableCorners (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (T : CurvatureTensor S) (o : SmoothManifolds.OrientationData.Orientation S)
    (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val)
    (R : PlanarRegion) (A : ∀ i, ArcPresentation (R.curve i))
    (s : Fin R.boundaryCount → ℝ) : Prop :=
  IntegrableOn (P202Specs.LocalGaussBonnet.curvatureIntegrand g T c hc) R.carrier ∧
  (∀ i j, IntervalIntegrable
    (P202Specs.LocalGaussBonnet.geodesicIntegrand g C o c hc (A i) j) volume 0 1) ∧
  ∀ i (j : Fin (A i).count),
    let α := chartInteriorAngleValue g o c hc (A i) (s i) j
    let ε := chartExteriorAngleValue g o c hc (A i) (s i) j
    IsOccupiedSectorAngle g o c hc R i (A i) (s i) j α ∧
      (0 < α ∧ α < 2 * Real.pi) ∧
      (ε < 0 ↔ Real.pi < α) ∧
      (SameRay ℝ (velocity (A i) j 1) (velocity (A i) (finRotate (A i).count j) 0) →
        ε = 0) ∧
      (DifferentiableAt ℝ (realLift (R.curve i).parametrization) ((A i).time j.succ) →
        ε = 0)

def LocalGaussBonnet : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] (S : SmoothManifold 2 .euclidean M)
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (T : CurvatureTensor S), RepresentsCurvature C T →
    ∀ (o : SmoothManifolds.OrientationData.Orientation S)
      (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val),
      PositiveChart (P202.VolumeData.cotangentBundle S) o c hc →
    ∀ (R : PlanarRegion), R.carrier ⊆ chartTarget c →
      ∃ h : HomologyFiniteType ℚ R.carrier,
        (∃ s, IsInducedBoundaryOrientation R s) ∧
        Nonempty (∀ i, ArcPresentation (R.curve i)) ∧
        ∀ (A : ∀ i, ArcPresentation (R.curve i)) (s : Fin R.boundaryCount → ℝ),
          IsInducedBoundaryOrientation R s →
          ChartIntegrableCorners g C T o c hc R A s ∧
          chartSum g C T o c hc R A s =
            2 * Real.pi * (Geo0702.Surface.PlaneRegions.Spec.topologicalEulerValue R.carrier h : ℝ)

/-- A one-component region whose coordinate carrier is the given disk and
whose boundary uses the given parametrization. -/
def DiskRegion (D : Set Plane) (q : RegularJordanCurve) (R : PlanarRegion) : Prop :=
  R.carrier = D ∧ R.domain = interior D ∧
    R.boundaryCount = 1 ∧ ∀ i, R.curve i = q

def DiskIsPlanarRegion : Prop :=
  ∀ (D : Set Plane) (q : RegularJordanCurve),
    Nonempty (Metric.closedBall (0 : Plane) 1 ≃ₜ D) →
    frontier D = q.trace → ∃ R : PlanarRegion, DiskRegion D q R

def DiskGaussBonnet : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] (S : SmoothManifold 2 .euclidean M)
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (T : CurvatureTensor S), RepresentsCurvature C T →
    ∀ (o : SmoothManifolds.OrientationData.Orientation S)
      (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val),
      PositiveChart (P202.VolumeData.cotangentBundle S) o c hc →
    ∀ (D : Set Plane), D ⊆ chartTarget c →
    ∀ (q : RegularJordanCurve), Nonempty (Metric.closedBall (0 : Plane) 1 ≃ₜ D) →
      frontier D = q.trace →
      ∃ R : PlanarRegion, DiskRegion D q R ∧
        (∃ s, IsInducedBoundaryOrientation R s) ∧
        Nonempty (∀ i, ArcPresentation (R.curve i)) ∧
        ∀ (A : ∀ i, ArcPresentation (R.curve i)) (s : Fin R.boundaryCount → ℝ),
          IsInducedBoundaryOrientation R s →
          ChartIntegrableCorners g C T o c hc R A s ∧ chartSum g C T o c hc R A s = 2 * Real.pi


/-- The positive chart with codomain written as the Euclidean integration
plane. The equivalence preserves the two coordinate values. -/
def planarChart (c : ModelChart 2 .euclidean M) : OpenPartialHomeomorph M Plane :=
  c.transHomeomorph ((Homeomorph.Set.univ (Euclidean 2)).trans
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearEquiv.toHomeomorph.symm)

def SurfaceDiskGaussBonnet : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] (S : SmoothManifold 2 .euclidean M)
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (T : CurvatureTensor S), RepresentsCurvature C T →
    ∀ (o : SmoothManifolds.OrientationData.Orientation S)
      (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val),
      PositiveChart (P202.VolumeData.cotangentBundle S) o c hc →
    ∀ (D : Set M), D ⊆ c.source →
    ∀ (q : RegularJordanCurve), Nonempty (Metric.closedBall (0 : Plane) 1 ≃ₜ D) →
      planarChart c '' frontier D = q.trace →
      ∃ R : PlanarRegion, DiskRegion (planarChart c '' D) q R ∧
        P202Specs.LocalGaussBonnet.chartPoint c '' R.carrier = D ∧
        (∃ s, IsInducedBoundaryOrientation R s) ∧
        Nonempty (∀ i, ArcPresentation (R.curve i)) ∧
        ∀ (A : ∀ i, ArcPresentation (R.curve i)) (s : Fin R.boundaryCount → ℝ),
          IsInducedBoundaryOrientation R s →
          ChartIntegrableCorners g C T o c hc R A s ∧ chartSum g C T o c hc R A s = 2 * Real.pi

end Specs.Geo0702.Surface.C0512
