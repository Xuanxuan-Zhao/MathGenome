import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Surface.PlaneRegions
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GlobalGaussBonnetLocalization

/-! Geometry shared by C05.12 and C05.13. The chart formula uses a positive
chart and the signs of the induced boundary traversals. The intrinsic
formula uses the metric density and the actual inward boundary normal. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Surface.SurfaceGeometry

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.ModelData
open Module
open P202.ConnectionData P202.CurvatureData P202.MetricData P202.SurfaceBoundaryData
open P202Specs.PlanarRegionTopology
open P202Specs.PlaneTurning (ArcPresentation)
open MeasureTheory

universe u

open P202Specs.LocalGaussBonnet renaming
  areaWeight → p202AreaWeight,
  curvatureIntegral → p202CurvatureIntegral,
  geodesicIntegral → p202GeodesicIntegral,
  interiorAngle → p202InteriorAngle,
  exteriorAngleSum → p202ExteriorAngleSum
open P202Specs.GlobalGaussBonnet renaming
  gaussianCurvature → p202GaussianCurvature,
  BoundaryPresentation → P202BoundaryPresentation,
  IsAreaMeasure → P202IsAreaMeasure,
  totalCurvature → p202TotalCurvature

def GaussianCurvatureType :=
  {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold 2 a M} → RiemannianMetric S → CurvatureTensor S → M → ℝ

def gaussianCurvatureValue : GaussianCurvatureType.{u} := @p202GaussianCurvature

def AreaWeightType :=
  {M : Type u} → [TopologicalSpace M] → {S : SmoothManifold 2 .euclidean M} →
  RiemannianMetric S → (c : ModelChart 2 .euclidean M) →
  c ∈ S.smoothStructure.val → Plane → ℝ

def areaWeightValue : AreaWeightType.{u} := @p202AreaWeight

def ChartCurvatureIntegralType :=
  {M : Type u} → [TopologicalSpace M] → {S : SmoothManifold 2 .euclidean M} →
  RiemannianMetric S → CurvatureTensor S → (c : ModelChart 2 .euclidean M) →
  c ∈ S.smoothStructure.val → PlanarRegion → ℝ

def chartCurvatureIntegralValue : ChartCurvatureIntegralType.{u} := @p202CurvatureIntegral

def ChartBoundaryIntegralType :=
  {M : Type u} → [TopologicalSpace M] → {S : SmoothManifold 2 .euclidean M} →
  RiemannianMetric S → Connection (tangentBundle S) → SmoothManifolds.OrientationData.Orientation S →
  (c : ModelChart 2 .euclidean M) → c ∈ S.smoothStructure.val →
  (R : PlanarRegion) → (∀ i, ArcPresentation (R.curve i)) →
  (Fin R.boundaryCount → ℝ) → ℝ

def chartBoundaryIntegralValue : ChartBoundaryIntegralType.{u} := @p202GeodesicIntegral

def ChartInteriorAngleType :=
  {M : Type u} → [TopologicalSpace M] → {S : SmoothManifold 2 .euclidean M} →
  {q : RegularJordanCurve} → RiemannianMetric S → SmoothManifolds.OrientationData.Orientation S →
  (c : ModelChart 2 .euclidean M) → c ∈ S.smoothStructure.val →
  (A : ArcPresentation q) → ℝ → Fin A.count → ℝ

def chartInteriorAngleValue : ChartInteriorAngleType.{u} := @p202InteriorAngle

def chartExteriorAngleValue : ChartInteriorAngleType.{u} :=
  fun g o c hc A s j => Real.pi - p202InteriorAngle g o c hc A s j

def ChartExteriorAngleSumType :=
  {M : Type u} → [TopologicalSpace M] → {S : SmoothManifold 2 .euclidean M} →
  RiemannianMetric S → SmoothManifolds.OrientationData.Orientation S →
  (c : ModelChart 2 .euclidean M) → c ∈ S.smoothStructure.val →
  (R : PlanarRegion) → (∀ i, ArcPresentation (R.curve i)) →
  (Fin R.boundaryCount → ℝ) → ℝ

def chartExteriorAngleSumValue : ChartExteriorAngleSumType.{u} := @p202ExteriorAngleSum

def IsAreaMeasureType :=
  {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold 2 a M} → RiemannianMetric S → @Measure M (borel M) → Prop

def isAreaMeasureValue : IsAreaMeasureType.{u} := @P202IsAreaMeasure

def TotalCurvatureType :=
  {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold 2 a M} →
  RiemannianMetric S → CurvatureTensor S → @Measure M (borel M) → ℝ

def totalCurvatureValue : TotalCurvatureType.{u} := @p202TotalCurvature

def BoundaryPresentationType :=
  {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold 2 a M} → RiemannianMetric S → Type u

def boundaryPresentationValue : BoundaryPresentationType.{u} := @P202BoundaryPresentation

def BoundaryCurvatureIntegralType :=
  {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold 2 a M} → {g : RiemannianMetric S} →
  P202BoundaryPresentation g → Connection (tangentBundle S) → ℝ

def boundaryCurvatureIntegralValue : BoundaryCurvatureIntegralType.{u} :=
  @P202Specs.GlobalGaussBonnet.BoundaryPresentation.curvatureIntegral

def RotationType :=
  {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold 2 a M} →
  RiemannianMetric S → SmoothManifolds.OrientationData.Orientation S →
  (p : M) → TangentSpace S p ≃ₗ[ℝ] TangentSpace S p

def rotationValue : RotationType.{u} := @P202.SurfaceBoundaryData.rotation

def PositiveBoundaryOrientationType :=
  {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold 2 a M} → SmoothManifolds.OrientationData.Orientation S →
  (p : M) → TangentSpace S p → TangentSpace S p → Prop

def positiveBoundaryOrientationValue : PositiveBoundaryOrientationType.{u} :=
  @P202.SurfaceBoundaryData.PositiveBoundaryOrientation

def GeodesicCurvatureType :=
  {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold 2 a M} → (C : Connection (tangentBundle S)) →
  (g : RiemannianMetric S) → P202.LeviCivitaData.IsLeviCivita g C →
  SmoothManifolds.OrientationData.Orientation S → RegularArc g → ℝ → ℝ

def geodesicCurvatureValue : GeodesicCurvatureType.{u} :=
  @P202.SurfaceBoundaryData.geodesicCurvature

def InwardBoundaryCurvatureType :=
  {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold 2 a M} → (C : Connection (tangentBundle S)) →
  (g : RiemannianMetric S) → P202.LeviCivitaData.IsLeviCivita g C →
  (c : RegularArc g) → {D : Set M} → (t : ℝ) →
  BoundarySideAt (S := S) D (c.curve t) → ℝ

def inwardBoundaryCurvatureValue : InwardBoundaryCurvatureType.{u} :=
  @P202.SurfaceBoundaryData.inwardBoundaryCurvature

def AreaDensityType :=
  {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold 2 a M} →
  RiemannianMetric S → SmoothManifolds.MetricVolumeData.DensityField S

def areaDensityValue : AreaDensityType.{u} := @P202.SurfaceBoundaryData.areaDensity

def GaussianCurvatureBasis : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 a M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
    P202.LeviCivitaData.IsLeviCivita g C →
    ∀ (T : CurvatureTensor S), RepresentsCurvature C T →
    ∀ (p : M) (b : Basis (Fin 2) ℝ (TangentSpace S p)),
      gaussianCurvatureValue g T p =
        pairing g p (T.val p (b 0) (b 1) (b 1)) (b 0) /
          (pairing g p (b 0) (b 0) * pairing g p (b 1) (b 1) -
            pairing g p (b 0) (b 1) ^ 2)

def ChartCornerSector : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    (g : RiemannianMetric S) (o : SmoothManifolds.OrientationData.Orientation S)
    (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val),
    P202Specs.ChartRegionStokes.PositiveChart (P202.VolumeData.cotangentBundle S) o c hc →
    ∀ R : PlanarRegion, R.carrier ⊆ P202Specs.ChartRegionStokes.chartTarget c →
    ∀ s : Fin R.boundaryCount → ℝ, IsInducedBoundaryOrientation R s →
    ∀ (i : Fin R.boundaryCount) (A : ArcPresentation (R.curve i)) (j : Fin A.count),
      P202Specs.MetricBoundaryTurning.IsOccupiedSectorAngle g o c hc R i A (s i) j
        (chartInteriorAngleValue g o c hc A (s i) j)

def ChartCornerAngles : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    (g : RiemannianMetric S) (o : SmoothManifolds.OrientationData.Orientation S)
    (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val),
    P202Specs.ChartRegionStokes.PositiveChart (P202.VolumeData.cotangentBundle S) o c hc →
    ∀ R : PlanarRegion, R.carrier ⊆ P202Specs.ChartRegionStokes.chartTarget c →
    ∀ s : Fin R.boundaryCount → ℝ, IsInducedBoundaryOrientation R s →
    ∀ (i : Fin R.boundaryCount) (A : ArcPresentation (R.curve i)) (j : Fin A.count),
      let α := chartInteriorAngleValue g o c hc A (s i) j
      let ε := chartExteriorAngleValue g o c hc A (s i) j
      (0 < α ∧ α < 2 * Real.pi) ∧ (ε < 0 ↔ Real.pi < α) ∧ (ε = 0 ↔ α = Real.pi)

def BoundaryIntegralEmpty : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 a M}
    {g : RiemannianMetric S} (B : P202BoundaryPresentation g)
    (C : Connection (tangentBundle S)),
    SmoothManifolds.BoundaryData.intrinsicBoundary S = ∅ →
    boundaryCurvatureIntegralValue B C = 0

def RotationEqInwardNormal : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 a M}
    (g : RiemannianMetric S) (o : SmoothManifolds.OrientationData.Orientation S)
    {D : Set M} {p : M} (b : BoundarySideAt (S := S) D p) (T : TangentSpace S p),
    scalarDerivative S b.definingFunction p T = 0 →
    pairing g p T T = 1 → positiveBoundaryOrientationValue o p T (boundaryNormal g b) →
    rotationValue g o p T = boundaryNormal g b ∧
      IsInwardUnitNormal g p (scalarDerivative S b.definingFunction p) (rotationValue g o p T)

def InwardBoundaryCurvatureReverse : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 a M}
    (C : Connection (tangentBundle S))
    (g : RiemannianMetric S) (hC : P202.LeviCivitaData.IsLeviCivita g C)
    (c : RegularArc g) {D : Set M} (s : ℝ)
    (b : BoundarySideAt (S := S) D (c.curve (-s))),
    -s ∈ Set.Ioo c.left c.right →
    pairing g (c.curve (-s))
      (curvatureVector C g (c.curve ∘ Neg.neg)
        (unitTangent g (c.curve ∘ Neg.neg) (fun t => -c.velocity (-t)))
        (fun t => tangentNorm g (c.curve (-t)) (-c.velocity (-t))) s)
      (boundaryNormal g b) = inwardBoundaryCurvatureValue C g hC c (-s) b

def AreaDensityCompatible : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 a M}
    (g : RiemannianMetric S),
    SmoothManifolds.MetricVolumeData.IsMetricDensity (P202.VolumeData.libraryMetric g)
      (areaDensityValue g) ∧
    SmoothManifolds.MetricVolumeData.IsSmoothDensity (areaDensityValue g) ∧
    ∀ o : SmoothManifolds.OrientationData.Orientation S,
      SmoothManifolds.DensityIntegrationData.absoluteTopForm (P202.VolumeData.volumeForm g o).field =
        areaDensityValue g

end Specs.Geo0702.Surface.SurfaceGeometry
