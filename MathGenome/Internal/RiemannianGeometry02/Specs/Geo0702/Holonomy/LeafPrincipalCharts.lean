import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafBundle

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Specs.Geo0702.Holonomy.LeafPrincipalCharts

open Set Bundle _root_.Geo0702
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.LieBracketData
  _root_.SmoothManifolds.TangentData
open P202.ConnectionData
open _root_.Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Core.TransportData (fiberCastValue transportAtValue)
open Specs.Geo0702.Holonomy.Accessible Specs.Geo0702.Holonomy.Horizontal
  Specs.Geo0702.Holonomy.ImmersedGroup

universe u v

variable {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B}

local notation "P" => {p : FrameTotal g // True}

variable [TopologicalSpace (ULift.{u} (O r))]
  {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L}
  {F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
    g (fun _ => True) L H}
  {ω : FrameConnection F C}

open Specs.Geo0702.Holonomy.LeafBundle (coordinateBall IsRadialPath FrameTransport)

/-- The principal bundle on the accessible orbit with radial transport charts. -/
structure LeafPrincipalCharts (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (X : CoordinateLiftFamily F ω) (u₀ : P)
    (D : @OrbitAtlas.Atlas _ P F.topology _ _ X.field u₀) (K : FiberGroup hC X u₀ D) where
  bundle : letI := F.topology
    @SmoothPrincipalBundle M K.subgroup _ K.topology _ n (orbitDimension X u₀ - n)
      .euclidean S K.manifold K.lieGroup (OrbitPoints X u₀) D.topology
  dimension_eq : n + (orbitDimension X u₀ - n) = orbitDimension X u₀
  manifold_eq : letI := F.topology
    letI := D.topology
    letI := K.topology
    cast (congrArg (fun d => @SmoothManifold d .euclidean (OrbitPoints X u₀) D.topology)
      dimension_eq) bundle.totalManifold = D.manifold
  projection : letI := F.topology
    letI := D.topology
    letI := K.topology
    ∀ q, bundle.proj q = F.bundle.proj q.val
  action : letI := F.topology
    letI := D.topology
    letI := K.topology
    ∀ q a, (bundle.action.act q a).val = F.bundle.action.act q.val a.val
  fiber_torsor : letI := F.topology
    letI := D.topology
    letI := K.topology
    ∀ q q', bundle.proj q = bundle.proj q' →
    ∃! a : K.subgroup, bundle.action.act q a = q'
  radial_charts : letI := F.topology
    letI := D.topology
    letI := K.topology
    ∀ (c : ModelChart n .euclidean M), c ∈ S.smoothStructure.val →
      ∀ p ∈ c.source, ∀ ε > 0,
        (∀ z ∈ Metric.ball (c p).val ε, (⟨z, mem_univ z⟩ : ModelSpace n .euclidean) ∈ c.target) →
        ∃ (T : PrincipalChart bundle.proj bundle.action), T ∈ bundle.charts ∧
          T.baseSet = coordinateBall c p ε ∧
          ∃ q₀ : OrbitPoints X u₀, bundle.proj q₀ = p ∧
            ∀ (x : T.baseSet) (a : K.subgroup),
              let q := (T.trivialization.symm (x, a)).val
              ∃ γ : PiecewiseSmoothPath S 0 1,
                IsRadialPath c p x.val γ ∧
                FrameTransport C γ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
                  (bundle.action.act q₀ a).val q.val ∧
                FrameTransport C γ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
                  q.val (bundle.action.act q₀ a).val

/-- A liftable accessible orbit in the orthonormal frame bundle with its
matrix group in the standard topology admits a principal bundle structure
in the given immersed orbit and holonomy fibre atlases. -/
def LeafPrincipalChartsExists : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    {g : SmoothFiberMetric B} {C : Connection B}
    {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
    {H : LieGroupStructure L}
    {F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
      g (fun _ => True) L H}
    {ω : FrameConnection F C}
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (X : CoordinateLiftFamily F ω) (u₀ : {p : FrameTotal g // True})
    (D : @OrbitAtlas.Atlas _ {p : FrameTotal g // True} F.topology _ _ X.field u₀)
    (K : FiberGroup hC X u₀ D),
    LiftsHorizontalPaths X u₀ D → Projection X u₀ D →
      Nonempty (LeafPrincipalCharts hC X u₀ D K)

end Specs.Geo0702.Holonomy.LeafPrincipalCharts
