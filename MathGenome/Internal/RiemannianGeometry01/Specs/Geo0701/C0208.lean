import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.IndexLemma
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.NoInteriorConjugate

set_option autoImplicit false

namespace Specs.Geo0701.C0208

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurvatureData P202.IndexLemmaData P202.LeviCivitaData
  P202.MetricData P202.NoInteriorConjugateData P202.SecondVariationData
open Set

universe u

/-- The boundary-value problem on an open geodesic, under terminal nonconjugacy. -/
def endpointType : Prop := P202Specs.Geometry.IndexLemma.endpointType.{u}

/-- The comparison on a compact restriction of an open geodesic. -/
def indexLemmaType : Prop := P202Specs.Geometry.IndexLemma.index_lemmaType.{u}

/-- Strict positivity on a compact restriction of an open geodesic. -/
def positiveDefiniteType : Prop := P202Specs.Geometry.IndexLemma.positive_definiteType.{u}

/-- The index lemma on an affine segment with one-sided derivatives at its ends.
The terminal fiber and all comparisons are on the original segment. -/
def segmentIndexLemmaType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (γ : ℝ → M) (b : ℝ), 0 < b → IsAffineGeodesicSegment C γ 0 b →
    (∀ t ∈ Ioc 0 b, ¬ SegmentConjugate C R γ 0 t) →
    (∀ z : TangentSpace S (γ b),
      ∃ J : (t : ℝ) → TangentSpace S (γ t),
        IsSegmentJacobiField C R γ 0 b J ∧ J 0 = 0 ∧ J b = z ∧
        (∀ K : (t : ℝ) → TangentSpace S (γ t),
          IsSegmentJacobiField C R γ 0 b K → K 0 = 0 → K b = z →
          ∀ t ∈ Icc 0 b, K t = J t) ∧
        ∀ V : (t : ℝ) → TangentSpace S (γ t),
          PiecewiseC1FieldOn γ V 0 b → V 0 = 0 → V b = z →
          indexForm g C R γ 0 b J J ≤ indexForm g C R γ 0 b V V ∧
          (indexForm g C R γ 0 b V V = indexForm g C R γ 0 b J J ↔
            ∀ t ∈ Icc 0 b, V t = J t)) ∧
    (∀ V : (t : ℝ) → TangentSpace S (γ t),
      PiecewiseC1FieldOn γ V 0 b → V 0 = 0 → V b = 0 →
      (∃ t ∈ Icc 0 b, V t ≠ 0) → 0 < indexForm g C R γ 0 b V V)

end Specs.Geo0701.C0208
