import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.RegularJordan
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ChartRegionStokes

noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology ComplexConjugate

namespace YeChenII.GreenFormulaSpec

open P202Specs.PlanarRegionTopology P202Specs.ChartRegionStokes

abbrev coordinates := RegularJordanSpec.jordanComplexCoordinates

/-- Green's theorem for a real one-form on a neighborhood of the closed region.
The boundary signs put the interior on the left on every component. -/
def greenFormula_type : Prop :=
  ∀ (R : PlanarRegion) (U : Set Plane) (omega : OneForm),
    IsOpen U → R.carrier ⊆ U → ContDiffOn ℝ 1 omega U →
    ∀ s : Fin R.boundaryCount → ℝ, IsInducedBoundaryOrientation R s →
      IntegrableOn (exteriorCoefficient omega) R.carrier ∧
      (∀ j, IntervalIntegrable (boundaryIntegrand omega (R.curve j)) volume 0 1) ∧
      bulkIntegral R omega = boundaryIntegral R omega s

/-- Divergence in the ordered orthonormal coordinate frame. -/
def divergence (V : Plane → Plane) (x : Plane) : ℝ :=
  fderiv ℝ V x (coordinateFrame 0) 0 + fderiv ℝ V x (coordinateFrame 1) 1

/-- Outward flux per unit parameter, before applying the orientation sign.
The outward normal times speed is the clockwise quarter-turn of the tangent. -/
def outwardFlux (V : Plane → Plane) (c : RegularJordanCurve) (t : ℝ) : ℝ :=
  let x := realLift c.parametrization t
  let v := deriv (realLift c.parametrization) t
  V x 0 * v 1 - V x 1 * v 0

def greenIntegrationByParts_type : Prop :=
  ∀ (R : PlanarRegion) (U : Set Plane) (u : Plane → ℝ) (V : Plane → Plane),
    IsOpen U → R.carrier ⊆ U → ContDiffOn ℝ 1 u U → ContDiffOn ℝ 1 V U →
    ∀ s : Fin R.boundaryCount → ℝ, IsInducedBoundaryOrientation R s →
      (∫ x in R.carrier, (u x * divergence V x +
        fderiv ℝ u x (V x))) =
      ∑ j, s j * (∫ t in (0 : ℝ)..1,
        u (realLift (R.curve j).parametrization t) * outwardFlux V (R.curve j) t)

/-- The positively directed contour integral of F(z) dz. -/
def contourDz (R : PlanarRegion) (F : ℂ → ℂ) (s : Fin R.boundaryCount → ℝ) : ℂ :=
  ∑ j, s j • (∫ t in (0 : ℝ)..1, F (coordinates (realLift (R.curve j).parametrization t)) *
    coordinates (deriv (realLift (R.curve j).parametrization) t))

def dbar (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ F z 1 + Complex.I * fderiv ℝ F z Complex.I) / 2

def greenDbar_type : Prop :=
  ∀ (R : PlanarRegion) (U : Set ℂ) (F : ℂ → ℂ),
    IsOpen U → coordinates '' R.carrier ⊆ U → ContDiffOn ℝ 1 F U →
    ∀ s : Fin R.boundaryCount → ℝ, IsInducedBoundaryOrientation R s →
      (∫ z in coordinates '' R.carrier, dbar F z ∂DiskSpec.planeArea) =
        (2 * Complex.I)⁻¹ * contourDz R F s

def greenSignedArea_type : Prop :=
  ∀ (R : PlanarRegion) (s : Fin R.boundaryCount → ℝ), IsInducedBoundaryOrientation R s →
    ((DiskSpec.planeArea (coordinates '' R.carrier)).toReal : ℂ) =
      (2 * Complex.I)⁻¹ * contourDz R (fun z => conj z) s

/-- Spherical area density in a standard conformal coordinate. -/
def chartAreaDensity (x : Plane) : ℝ := DiskSpec.sphericalDensity (coordinates x) ^ 2

/-- Green integration by parts in the finite or reciprocal sphere coordinate.
The spherical divergence is the coordinate divergence of the area-weighted
field divided by the area density. Boundary flux uses the same area density. -/
def greenSphericalIntegrationByParts_type : Prop :=
  ∀ (R : PlanarRegion) (U : Set Plane) (u : Plane → ℝ) (V : Plane → Plane),
    IsOpen U → R.carrier ⊆ U → ContDiffOn ℝ 1 u U → ContDiffOn ℝ 1 V U →
    ∀ s : Fin R.boundaryCount → ℝ, IsInducedBoundaryOrientation R s →
      (∫ x in R.carrier, chartAreaDensity x *
        (u x * (divergence (fun y => chartAreaDensity y • V y) x / chartAreaDensity x) +
          fderiv ℝ u x (V x))) =
      ∑ j, s j * (∫ t in (0 : ℝ)..1,
        (u (realLift (R.curve j).parametrization t) *
          chartAreaDensity (realLift (R.curve j).parametrization t)) *
          outwardFlux V (R.curve j) t)

open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.OrientationData

/-- Local Stokes on the sphere in a positive chart, in particular in a
conformal chart with its complex orientation. The one-form is pulled back
by the actual tangent map of the inverse chart. -/
def greenSphereChart_type : Prop :=
  ∀ (S : SmoothManifold 2 .euclidean DiskSpec.S) (C : CotangentBundle S)
    (o : Orientation S) (c : ModelChart 2 .euclidean DiskSpec.S)
    (hc : c ∈ S.smoothStructure.val), PositiveChart C o c hc →
    ∀ (R : PlanarRegion) (U : Set Plane) (omega : Field S 1),
      IsOpen U → R.carrier ⊆ U → U ⊆ chartTarget c →
      ContDiffOn ℝ 1 (chartOneForm C c hc omega) U →
      ∀ s : Fin R.boundaryCount → ℝ, IsInducedBoundaryOrientation R s →
        IntegrableOn (exteriorCoefficient (chartOneForm C c hc omega)) R.carrier ∧
        (∀ j, IntervalIntegrable
          (boundaryIntegrand (chartOneForm C c hc omega) (R.curve j)) volume 0 1) ∧
        bulkIntegral R (chartOneForm C c hc omega) =
          boundaryIntegral R (chartOneForm C c hc omega) s

/-- A bounded domain with its prescribed finite disjoint boundary curves. -/
structure GreenRegionData where
  domain : Set Plane
  open_domain : IsOpen domain
  connected_domain : IsConnected domain
  bounded_domain : Bornology.IsBounded domain
  boundaryCount : ℕ
  boundaryCount_pos : 1 ≤ boundaryCount
  curve : Fin boundaryCount → RegularJordanCurve
  disjoint_curves : Pairwise (fun i j => Disjoint (curve i).trace (curve j).trace)
  frontier_eq : frontier domain = ⋃ i, (curve i).trace

def GreenRegionData.toPlanarRegion (D : GreenRegionData)
    (h : LocallyOneSided D.domain) : PlanarRegion where
  domain := D.domain
  open_domain := D.open_domain
  connected_domain := D.connected_domain
  compact_closure := D.bounded_domain.isCompact_closure
  boundaryCount := D.boundaryCount
  boundaryCount_pos := D.boundaryCount_pos
  curve := D.curve
  disjoint_curves := D.disjoint_curves
  boundary_eq := D.frontier_eq
  one_sided := h

/-- The finite boundary data determine a region and coherent interior-left
signs. The same signs work in every Green identity, including the chart
identity for a pulled-back one-form. -/
def GreenIdentities (D : GreenRegionData) : Prop :=
  ∃ h : LocallyOneSided D.domain,
    let R := D.toPlanarRegion h
    ∃ s : Fin D.boundaryCount → ℝ, IsInducedBoundaryOrientation R s ∧
      (∀ (U : Set Plane) (omega : OneForm),
        IsOpen U → closure D.domain ⊆ U → ContDiffOn ℝ 1 omega U →
        IntegrableOn (exteriorCoefficient omega) R.carrier ∧
        (∀ j, IntervalIntegrable (boundaryIntegrand omega (D.curve j)) volume 0 1) ∧
        bulkIntegral R omega = boundaryIntegral R omega s) ∧
      (∀ (U : Set Plane) (u : Plane → ℝ) (V : Plane → Plane),
        IsOpen U → closure D.domain ⊆ U → ContDiffOn ℝ 1 u U → ContDiffOn ℝ 1 V U →
        (∫ x in D.domain, (u x * divergence V x + fderiv ℝ u x (V x))) =
          ∑ j, s j * (∫ t in (0 : ℝ)..1,
            u (realLift (D.curve j).parametrization t) * outwardFlux V (D.curve j) t)) ∧
      (∀ (U : Set ℂ) (F : ℂ → ℂ),
        IsOpen U → coordinates '' closure D.domain ⊆ U → ContDiffOn ℝ 1 F U →
        (∫ z in coordinates '' D.domain, dbar F z ∂DiskSpec.planeArea) =
          (2 * Complex.I)⁻¹ * contourDz R F s) ∧
      (((DiskSpec.planeArea (coordinates '' D.domain)).toReal : ℂ) =
        (2 * Complex.I)⁻¹ * contourDz R (fun z => conj z) s) ∧
      (∀ (U : Set Plane) (u : Plane → ℝ) (V : Plane → Plane),
        IsOpen U → closure D.domain ⊆ U → ContDiffOn ℝ 1 u U → ContDiffOn ℝ 1 V U →
        (∫ x in D.domain, chartAreaDensity x *
          (u x * (divergence (fun y => chartAreaDensity y • V y) x / chartAreaDensity x) +
            fderiv ℝ u x (V x))) =
          ∑ j, s j * (∫ t in (0 : ℝ)..1,
            (u (realLift (D.curve j).parametrization t) *
              chartAreaDensity (realLift (D.curve j).parametrization t)) *
            outwardFlux V (D.curve j) t)) ∧
      (∀ (S : SmoothManifold 2 .euclidean DiskSpec.S) (C : CotangentBundle S)
        (o : Orientation S) (c : ModelChart 2 .euclidean DiskSpec.S),
        ∀ (hc : c ∈ S.smoothStructure.val), PositiveChart C o c hc →
        ∀ (U : Set Plane) (omega : Field S 1),
          IsOpen U → closure D.domain ⊆ U → U ⊆ chartTarget c →
          ContDiffOn ℝ 1 (chartOneForm C c hc omega) U →
          IntegrableOn (exteriorCoefficient (chartOneForm C c hc omega)) R.carrier ∧
          (∀ j, IntervalIntegrable
            (boundaryIntegrand (chartOneForm C c hc omega) (D.curve j)) volume 0 1) ∧
          bulkIntegral R (chartOneForm C c hc omega) =
            boundaryIntegral R (chartOneForm C c hc omega) s)

def greenRegularBoundary_type : Prop := ∀ D : GreenRegionData, GreenIdentities D

/-- The round disk data used for annuli and local excisions. -/
def greenRoundDisk_type : Prop :=
  ∀ (p : Plane) (r : ℝ), 0 < r → ∃ D : GreenRegionData,
    D.domain = Metric.ball p r ∧ D.boundaryCount = 1 ∧ GreenIdentities D

/-- Excision of an interior closed disk appends its circle to the original
boundary family. All Green identities use the signs induced by the retained
domain on this enlarged family. -/
def greenExcisedDisk_type : Prop :=
  ∀ (D : GreenRegionData) (p : Plane) (r : ℝ), 0 < r →
    Metric.closedBall p r ⊆ D.domain →
    ∃ E : GreenRegionData, E.domain = D.domain \ Metric.closedBall p r ∧
      E.boundaryCount = D.boundaryCount + 1 ∧
      (∀ i, ∃ j, E.curve j = D.curve i) ∧
      (∃ j, (E.curve j).trace = Metric.sphere p r) ∧ GreenIdentities E

end YeChenII.GreenFormulaSpec
