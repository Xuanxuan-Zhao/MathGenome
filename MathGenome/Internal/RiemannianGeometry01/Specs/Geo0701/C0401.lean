import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.NormalJacobiSystem
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PrecutSegment
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialHessian
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ShapeAsymptotics

set_option autoImplicit false

open scoped BigOperators ENNReal
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurvatureData
  P202.LeviCivitaData P202.ExponentialData
open P202.CutTimeData (UnitDirection)
open P202.CompleteExponentialData
open P202.PolarVolumeData (IsOrthonormalNormalFrame)
open Geo0701Specs.RadialData
open Specs.Geo0701.LocalScalar

namespace Geo0701Specs.C0401

universe u

def normalSystemType : Prop := NormalJacobiSystem.normal_frame_existsType.{u}

def systemInFrameType : Prop := NormalJacobiSystem.exists_in_frameType.{u}

/-- The Hessian and Laplacian of the distance in the radial and normal directions. -/
def shapeType : Prop := RadialHessian.shapeType.{u}

/-- In normal coordinates the shape operator is self-adjoint and solves the
matrix Riccati equation with the radial curvature operator. -/
def riccatiType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) (D : RadialData.NormalJacobiSystem C R F p v),
      IsOrthonormalNormalFrame g D →
    ∀ (t : ℝ), 0 < t → ENNReal.ofReal t < cutTime g F p v →
      (∀ x y : Euclidean (n - 1),
        ∑ i, shapeOperator D t x i * y i = ∑ i, x i * shapeOperator D t y i) ∧
      HasDerivAt (shapeOperator D)
        (-(shapeOperator D t * shapeOperator D t + D.curvature t)) t

/-- The positive signed determinant is the density relative to radial Lebesgue
measure and the metric sphere measure. Its logarithmic derivative is the normal
trace, which equals the Laplacian by `shapeType`. -/
def densityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) (D : RadialData.NormalJacobiSystem C R F p v),
      IsOrthonormalNormalFrame g D →
    ∀ (t : ℝ), 0 < t → ENNReal.ofReal t < cutTime g F p v →
      let j := radialDensity g F p v
      let traceS := LinearMap.trace ℝ (Euclidean (n - 1)) (shapeOperator D t).toLinearMap
      j t = LinearMap.det (D.A t).toLinearMap ∧ 0 < j t ∧
      HasDerivAt (fun s => Real.log (j s)) traceS t ∧
      traceS = laplacianValue g C (lengthDistance g p) (F.curve ⟨p, v.val⟩ t).1

/-- The angular metric evolves by twice the shape operator pulled back through
the angular differential. The vector `Z` is the angular representative of
the image of `X` under that transported operator. -/
def angularMetricType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) (D : RadialData.NormalJacobiSystem C R F p v),
      IsOrthonormalNormalFrame g D →
    ∀ (t : ℝ), 0 < t → ENNReal.ofReal t < cutTime g F p v →
      ∃ h : fiberExponential F p (t • v.val) = (F.curve ⟨p, v.val⟩ t).1,
        let L := angularDifferentialAlong g F p v t h
        ∀ X Y : angularSpace g p v, ∃ (x : Euclidean (n - 1)) (Z : angularSpace g p v),
          L X = D.frame t x ∧ L Z = D.frame t (shapeOperator D t x) ∧
          HasDerivAt (fun s => angularMetric g F p v s X Y) (2 * angularMetric g F p v t Z Y) t

def nearZeroType : Prop := ShapeAsymptotics.nearZeroType.{u}

def completeCutTimeType : Prop := Specs.Geo0701.PrecutSegment.cutTime_eq_of_completeType.{u}

end Geo0701Specs.C0401
