import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialData
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LocalScalar
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions

set_option autoImplicit false

open scoped ENNReal
open Set
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.RicciData P202.CompleteExponentialData
open P202.CutTimeData (UnitDirection)
open Geo0701Specs.RadialData
open Specs.Geo0701.LocalScalar

namespace Specs.Geo0701.C0402

universe u

/-- C04.02. The two Hessian comparisons are inequalities of quadratic forms
on the full tangent space. Each bound uses its own curvature hypothesis on
the closed radial segment from the center to the evaluation point. -/
def radialComparisonType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}, 2 ≤ n →
    ∀ (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) (k t : ℝ),
    t ∈ ModelFunctions.comparisonIntervalValue k →
    ENNReal.ofReal t < cutTime g F p v →
    let q := F.curve ⟨p, v.val⟩
    let x := (q t).1
    let r := lengthDistance g p
    let c := ModelFunctions.comparisonCotangentValue k t
    let comparison := fun w : TangentSpace S x =>
      c * (pairing g x w w - (differentialValue S r x w)^2)
    ((∀ a ∈ Icc 0 t, ∀ W : TangentSpace S (q a).1,
      ∀ hW : LinearIndependent ℝ ![W, (q a).2],
        k ≤ sectionalCurvature g R (q a).1 W (q a).2 hW) →
      ∀ w : TangentSpace S x, hessianValue g C r x w w ≤ comparison w) ∧
    ((∀ a ∈ Icc 0 t, ∀ W : TangentSpace S (q a).1,
      ∀ hW : LinearIndependent ℝ ![W, (q a).2],
        sectionalCurvature g R (q a).1 W (q a).2 hW ≤ k) →
      ∀ w : TangentSpace S x, comparison w ≤ hessianValue g C r x w w) ∧
    ((∀ a ∈ Icc 0 t, ((n - 1 : ℕ) : ℝ) * k ≤ ricci R (q a).1 (q a).2 (q a).2) →
      laplacianValue g C r x ≤ ((n - 1 : ℕ) : ℝ) * c)

end Specs.Geo0701.C0402
