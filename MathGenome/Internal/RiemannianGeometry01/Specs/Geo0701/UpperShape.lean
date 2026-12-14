import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialData
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions

set_option autoImplicit false

open scoped BigOperators
open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.CurvatureData P202.CutTimeData
open Geo0701Specs.RadialData

namespace Specs.Geo0701.UpperShape

universe u

/-- Upper quadratic-form comparison for the radial shape operator on a
positive segment with invertible normal Jacobi tensors. -/
def shapeOperator_leType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
    2 ≤ n →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) (D : NormalJacobiSystem C R F p v),
    P202.PolarVolumeData.IsOrthonormalNormalFrame g D →
    ∀ (k t : ℝ), t ∈ ModelFunctions.comparisonIntervalValue k →
    Icc 0 t ⊆ timeDomain F p v →
    (∀ a ∈ Ioc 0 t, Function.Bijective (D.A a)) →
    (∀ a ∈ Icc 0 t, ∀ X : TangentSpace S (F.curve ⟨p, v.val⟩ a).1,
      ∀ h : LinearIndependent ℝ ![X, (F.curve ⟨p, v.val⟩ a).2],
        k ≤ sectionalCurvature g R (F.curve ⟨p, v.val⟩ a).1 X
          (F.curve ⟨p, v.val⟩ a).2 h) →
    ∀ z : Euclidean (n - 1),
      (∑ i, (shapeOperator D t z) i * z i) ≤
        ModelFunctions.comparisonCotangentValue k t * (∑ i, z i ^ 2)

end Specs.Geo0701.UpperShape
