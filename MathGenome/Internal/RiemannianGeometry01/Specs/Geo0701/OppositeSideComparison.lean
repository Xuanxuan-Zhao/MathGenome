import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelSideEquation
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CurvatureAlgebra

set_option autoImplicit false

namespace Specs.Geo0701.OppositeSideComparison

open Set
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.CompletenessData P202.CompleteExponentialData P202.SpaceFormData
  P202.HyperboloidData P202.ModelPolarData
open TriangleData

universe u v

/-- Compare the distances from vertex `i + 2` to side `i` at the same
arclength. The endpoints agree, including the entire interval of a zero side. -/
def Comparison {m : ℕ} {N : Type v} [TopologicalSpace N]
    {S' : SmoothManifold m .euclidean N} (k : ℝ) (g' : RiemannianMetric S')
    (C' : Connection (tangentBundle S')) : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M],
    2 ≤ n →
    ∀ {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
      LengthMetricComplete g →
      ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
      ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
        (∀ (x : M) (X Y : TangentSpace S x) (h : LinearIndependent ℝ ![X, Y]),
          k ≤ sectionalCurvature g R x X Y h) →
        ∀ (T : Triangle g C) (T' : Triangle g' C'), Matches T T' →
          (0 < k → T.perimeter < 2 * (Real.pi / Real.sqrt k)) →
          ∀ (i : Fin 3) (t : ℝ), t ∈ Icc 0 (T.side i).length →
            let d := lengthDistance g (T.vertex (i + 2)) ((T.side i).point t)
            let d' := lengthDistance g' (T'.vertex (i + 2)) ((T'.side i).point t)
            d' ≤ d ∧ (t = 0 ∨ t = (T.side i).length → d' = d)

def euclideanType : Prop :=
  ∀ G : EuclideanModel 2, G.Conclusion →
    Comparison.{u, _} 0 G.metric G.connection

def sphericalType : Prop :=
  ∀ (k : ℝ), 0 < k →
    ∀ (A : EuclideanModel 3) (B : SphericalModel 2 (Real.sqrt k)⁻¹ A),
      B.Conclusion → Comparison.{u, _} k B.metric B.connection

def hyperbolicType : Prop :=
  ∀ (k : ℝ), k < 0 →
    ∀ (S : SmoothManifold 2 .euclidean (Hyperboloid 2 (Real.sqrt (-k))⁻¹))
      (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
      HasProjectionChart S → IsInduced g → IsLeviCivita g C →
        Comparison.{u, _} k g C

end Specs.Geo0701.OppositeSideComparison
