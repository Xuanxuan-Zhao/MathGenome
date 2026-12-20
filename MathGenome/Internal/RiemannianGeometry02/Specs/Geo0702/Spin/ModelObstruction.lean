import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinObstruction
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.FrameTransport
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Nerve
import Mathlib.Topology.VectorBundle.Constructions

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace Specs.Geo0702.Spin.ModelObstruction

open Bundle TopologicalSpace
open scoped Bundle
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open SmoothManifolds.TangentData SmoothManifolds.LieBracketData
open P202.MetricData P202.ConnectionData
open Geo0702.Spin.Nerve (nerve vertexStar)
open Geo0702.SpinCoverSpec Geo0702.DoubleObstruction.Spec
open Specs.Geo0702.Core.Principal (pullback)
open Specs.Geo0702.Spin.FrameTransport
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.SplitObstruction (liftedSpinCover)
open Specs.Geo0702.Spin.StiefelWhitney (w)
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.Augmentation.Spec (GoodCover)

universe u

local instance pulledAddCommGroup {M X : Type u} {E : M → Type u}
    [∀ x, AddCommGroup (E x)] (h : X → M) (x : X) : AddCommGroup ((h *ᵖ E) x) :=
  inferInstanceAs (AddCommGroup (E (h x)))

/-- On the nerve CW model the obstruction of the pulled-back oriented
orthonormal frames, computed on the vertex stars, is uniquely the second
Stiefel–Whitney class of the metric tangent pullback. -/
def ModelObstruction : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (m + 1) .euclidean M) (g : RiemannianMetric S),
    letI := (tangentRealization S).space.topology
    ∀ (o : TangentOrientation S)
      (B : MetricBundle.UnderlyingMetricBundle (tangentBundle S) g)
      {L : SmoothManifold (MatrixGroup.dim (m + 1)) .euclidean
        (ULift.{u} (MatrixGroup.SO (m + 1)))} {J : LieGroupStructure L}
      (F : OrientedFrameBundle g o L J)
      (hr : 2 ≤ m + 1) (e : Geo0702.SpinActionSpec.SO (m + 1) ≃* MatrixGroup.SO (m + 1)),
    IsFrameEquiv e →
    ∀ (q : CentralDoubleCover (liftedSpinCover.{u} hr e))
      {ι : Type u} [LinearOrder ι] (U : Geo0702.Spin.Nerve.OpenCover M ι),
    let K := nerve U.sets
    let X := K.Realization
    ∀ (f : C(M, X)) (h : C(X, M)),
    (h.comp f).Homotopic (ContinuousMap.id M) →
    (f.comp h).Homotopic (ContinuousMap.id X) →
    letI := F.topology
    let P := pullback F.bundle.toPrincipalBundle h h.continuous
    ∃ (V : OpenCover (TopCat.of X) ι) (hmet : MetrizableSpace X)
      (hpath : LocallyPathConnectedSpace X)
      (A : MetricBundle m _ ((h : X → M) *ᵖ (TangentSpace S))),
      letI := hmet
      letI := hpath
      V.sets = vertexStar K ∧ GoodCover V ∧
      (∀ i, A.chart i = (B.val.chart i).pullback h) ∧
      (∀ x, A.metric x = B.val.metric (h x)) ∧
      w A 2 (by decide) hr =
        Geo0702.Cohomology.Spec.pullback (ZMod 2) (TopCat.ofHom h) 2
          (w B.val 2 (by decide) hr) ∧
      IsObstruction q P V (w A 2 (by decide) hr) ∧
      ∀ c : SingularClass X, IsObstruction q P V c → c = w A 2 (by decide) hr

end Specs.Geo0702.Spin.ModelObstruction
