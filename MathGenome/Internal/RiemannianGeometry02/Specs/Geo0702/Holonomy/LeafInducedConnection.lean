import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafPrincipalCharts

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Specs.Geo0702.Holonomy.LeafInducedConnection

open Bundle _root_.Geo0702
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.LieBracketData
  _root_.SmoothManifolds.TangentData
open P202.ConnectionData
open _root_.Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Holonomy.Accessible Specs.Geo0702.Holonomy.Horizontal
  Specs.Geo0702.Holonomy.ImmersedGroup

universe u v

open Specs.Geo0702.Holonomy.LeafPrincipalCharts (LeafPrincipalCharts)

/-- The inclusion of the accessible leaf carries the horizontal spaces of
an induced principal connection onto the ambient horizontal spaces. -/
def LeafInducedConnectionExists : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    {g : SmoothFiberMetric B} {C : Connection B}
    [TopologicalSpace (ULift.{u} (O r))]
    {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
    {H : LieGroupStructure L}
    {F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
      g (fun _ => True) L H}
    {ω : FrameConnection F C}
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (X : CoordinateLiftFamily F ω) (u₀ : {_p : FrameTotal g // True})
    (D : @OrbitAtlas.Atlas _ {_p : FrameTotal g // True} F.topology _ _ X.field u₀)
    (K : FiberGroup hC X u₀ D)
    (Q : LeafPrincipalCharts hC X u₀ D K),
    letI := F.topology
    letI := D.topology
    letI := K.topology
    ∃ (hj : IsSmoothMap Q.bundle.totalManifold F.bundle.totalManifold Subtype.val)
      (conn : PrincipalConnection Q.bundle),
      ∀ q, (horizontalSpace Q.bundle conn q).map
        (differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q) =
          horizontalSpace F.bundle ω.connection q.val

end Specs.Geo0702.Holonomy.LeafInducedConnection
