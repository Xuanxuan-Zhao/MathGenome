import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialData
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PrecutGradient
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LocalScalarCalculus

set_option autoImplicit false

open scoped ENNReal
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurvatureData
  P202.LeviCivitaData P202.CurveConnectionData
open P202.CutTimeData (UnitDirection)
open P202.CompleteExponentialData
open P202.PolarVolumeData (IsOrthonormalNormalFrame)
open Geo0701Specs.RadialData
open Specs.Geo0701.LocalScalar

namespace Geo0701Specs.RadialHessian

universe u

/-- The covariant derivative of the radial distance gradient in the radial direction. -/
def radialType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) (t : ℝ),
      0 < t → ENNReal.ofReal t < cutTime g F p v →
      let q := F.curve ⟨p, v.val⟩
      gradientDerivativeValue g C (lengthDistance g p) (q t).1 (q t).2 = 0

/-- On angular Jacobi fields the gradient derivative is their covariant time
derivative, whose coefficient in the parallel frame is B(t)z. -/
def angularType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) (D : NormalJacobiSystem C R F p v),
      IsOrthonormalNormalFrame g D →
    ∀ (t : ℝ), 0 < t → ENNReal.ofReal t < cutTime g F p v →
    ∀ (z : Euclidean (n - 1)),
      let q := F.curve ⟨p, v.val⟩
      let J := fun s => D.frame s (D.A s z)
      gradientDerivativeValue g C (lengthDistance g p) (q t).1 (J t) =
        D.frame t (D.B t z) ∧
      HasCovariantDerivativeAt C (fun s => (q s).1) J t (D.frame t (D.B t z))

/-- The Hessian has a zero radial row and column and the normal block is
B(t)A(t)⁻¹. Its full trace is the trace of that normal block. -/
def shapeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) (D : NormalJacobiSystem C R F p v),
      IsOrthonormalNormalFrame g D →
    ∀ (t : ℝ), 0 < t → ENNReal.ofReal t < cutTime g F p v →
      let q := F.curve ⟨p, v.val⟩
      let r := lengthDistance g p
      let H := gradientDerivativeValue g C r (q t).1
      let Hess := hessianValue g C r (q t).1
      Function.Bijective (D.A t) ∧
      H (q t).2 = 0 ∧
      (∀ w, Hess (q t).2 w = 0 ∧ Hess w (q t).2 = 0) ∧
      (∀ z, H (D.frame t z) = D.frame t (shapeOperator D t z)) ∧
      laplacianValue g C r (q t).1 =
        LinearMap.trace ℝ (Euclidean (n - 1)) (shapeOperator D t).toLinearMap

end Geo0701Specs.RadialHessian
