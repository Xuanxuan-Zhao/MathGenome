import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.SubmersionData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CurvatureAlgebra

set_option autoImplicit false

namespace Specs.Geo0702.Curvature.C0609

open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
open Specs.Geo0702.Curvature.SubmersionData

universe u

/-- Horizontal sectional curvature of a Riemannian submersion.
The connections and curvature tensors are the metric's Levi-Civita data. -/
def HorizontalSectionalCurvature : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    (hf : IsSmoothMap S T f),
    (∀ p, Function.Surjective (differential S T f hf p)) →
    (∀ (p : M) (v w : horizontalSpaceValue g hf p),
      pairing h (f p) (differential S T f hf p v) (differential S T f hf p w) =
        pairing g p v w) →
    ∀ (C : Connection (tangentBundle S)) (D : Connection (tangentBundle T))
    (R : CurvatureTensor S) (Q : CurvatureTensor T),
    IsLeviCivita g C → IsLeviCivita h D → RepresentsCurvature C R → RepresentsCurvature D Q →
    ∀ {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
    (X Y : localFieldValue S U) (X₀ Y₀ : localFieldValue T V),
    basicHorizontalLiftValue g hf X X₀ → basicHorizontalLiftValue g hf Y Y₀ →
    ∀ p : U,
      pairing g p (X.val p) (X.val p) = 1 →
      pairing g p (Y.val p) (Y.val p) = 1 →
      pairing g p (X.val p) (Y.val p) = 0 →
      let x := differential S T f hf p (X.val p)
      let y := differential S T f hf p (Y.val p)
      ∃ (i : LinearIndependent ℝ ![X.val p, Y.val p])
        (j : LinearIndependent ℝ ![x, y]),
        sectionalCurvature h Q (f p) x y j =
          sectionalCurvature g R p (X.val p) (Y.val p) i +
            3 * tangentNorm g p (oneillAValue g hf X Y p) ^ 2

end Specs.Geo0702.Curvature.C0609
