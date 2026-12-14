import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialData

open scoped BigOperators
open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurvatureData
  P202.LeviCivitaData

namespace Geo0701Specs.LowerShape

universe u

/-- A sectional upper bound along the radial segment gives a quadratic lower
bound for the radial shape operator in the parallel orthonormal frame. -/
def shape_lower_boundType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)}
    {R : CurvatureTensor S} {F : CurveFamily (Phase S)},
    IsLeviCivita g C → RepresentsCurvature C R → IsMaximalFamily S C F →
    2 ≤ n → ∀ {p : M} {v : P202.CutTimeData.UnitDirection g p}
      (D : RadialData.NormalJacobiSystem C R F p v),
    P202.PolarVolumeData.IsOrthonormalNormalFrame g D →
    ∀ {k t : ℝ}, t ∈ Specs.Geo0701.ModelFunctions.comparisonIntervalValue k →
    Icc 0 t ⊆ RadialData.timeDomain F p v →
    (∀ u ∈ Ioc 0 t, Function.Bijective (D.A u)) →
    (let q := F.curve ⟨p, v.val⟩
     ∀ u ∈ Icc 0 t, ∀ X : TangentSpace S (q u).1,
       pairing g (q u).1 X (q u).2 = 0 →
       ∀ hX : LinearIndependent ℝ ![X, (q u).2],
         sectionalCurvature g R (q u).1 X (q u).2 hX ≤ k) →
    ∀ w : Euclidean (n - 1),
      Specs.Geo0701.ModelFunctions.comparisonCotangentValue k t * (∑ i, w i * w i) ≤
        ∑ i, (RadialData.shapeOperator D t w) i * w i

end Geo0701Specs.LowerShape
