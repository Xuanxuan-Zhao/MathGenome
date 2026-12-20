import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SplitObstruction
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import Mathlib.Topology.Metrizable.Urysohn

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Specs.Geo0702.Spin.SpinObstruction

open Geo0702.FrameData Geo0702.DoubleObstruction.Spec Geo0702.SpinCoverSpec
open SmoothManifolds.AtlasData SmoothManifolds.LieBracketData
open P202.MetricData P202.ConnectionData
open Specs.Geo0702.Core.Frames (FramePrincipal)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.SplitObstruction (liftedSpinCover)
open Specs.Geo0702.Spin.StiefelWhitney (w)
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.Augmentation.Spec (GoodCover)

universe u

/-- The singular obstruction of the spin double cover of the actual
oriented orthonormal tangent frames is the second Stiefel–Whitney class.
Both classes use ordinary singular cohomology with coefficients in ZMod 2. -/
def SpinObstruction : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (m + 1) .euclidean M) (g : RiemannianMetric S),
    letI := (tangentRealization S).space.topology
    letI := S.topologicalManifold.hausdorff
    letI := S.topologicalManifold.secondCountable
    letI := SmoothManifolds.TopologicalManifold.regularSpace S.topologicalManifold
    letI : TopologicalSpace.MetrizableSpace M := inferInstance
    letI := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
    ∀ (o : BundleOrientation (tangentBundle S))
      (B : MetricBundle.UnderlyingMetricBundle (tangentBundle S) g)
      {L : SmoothManifold (MatrixGroup.dim (m + 1)) .euclidean
        (ULift.{u} (MatrixGroup.SO (m + 1)))} {H : LieGroupStructure L}
      (F : FramePrincipal (fun h : ULift.{u} (MatrixGroup.SO (m + 1)) =>
        (h.down : MatrixGroup.Mat (m + 1))) g (IsPositiveFrame o) L H)
      (hr : 2 ≤ m + 1) (e : Geo0702.SpinActionSpec.SO (m + 1) ≃* MatrixGroup.SO (m + 1)),
    IsFrameEquiv e →
    ∀ (q : CentralDoubleCover (liftedSpinCover.{u} hr e))
      {α : Type u} [LinearOrder α] (U : OpenCover (TopCat.of M) α), GoodCover U →
    ∀ (c : SingularClass M),
      letI := F.topology
      IsObstruction q F.bundle.toPrincipalBundle U c →
      c = w B.val 2 (by decide) hr

end Specs.Geo0702.Spin.SpinObstruction
