import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafBundle

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Specs.Geo0702.Holonomy.LeafRadialSection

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

open Specs.Geo0702.Holonomy.LeafBundle
open Specs.Geo0702.Holonomy.OrbitData (openManifold)

/-- Parallel transport along the actual radial segments gives a smooth
section of the projection in the intrinsic orbit atlas. -/
def SmoothRadialSection : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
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
    (D : @OrbitAtlas.Atlas _ {q : FrameTotal g // True} F.topology _ _ X.field u₀)
    (hD : LiftsHorizontalPaths X u₀ D)
    (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val)
    (p : M) (ε : ℝ) (hp : p ∈ coordinateBall c p ε)
    (hball : ∀ z ∈ Metric.ball (c p).val ε,
      (⟨z, mem_univ z⟩ : ModelSpace n .euclidean) ∈ c.target)
    (q₀ : OrbitPoints X u₀)
    (hq₀ : letI := F.topology; F.bundle.proj q₀.val = p),
  letI := F.topology
  letI := D.topology
  ∃ (hU : IsOpen (coordinateBall c p ε)) (s : coordinateBall c p ε → OrbitPoints X u₀),
    IsSmoothMap (openManifold S ⟨coordinateBall c p ε, hU⟩) D.manifold s ∧
    ∀ x, F.bundle.proj (s x).val = x.val ∧
      ∃ γ : PiecewiseSmoothPath S 0 1,
        IsRadialPath c p x.val γ ∧
        FrameTransport C γ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ q₀.val (s x).val ∧
        FrameTransport C γ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ (s x).val q₀.val

/-- Frame transport commutes with the ambient right action. -/
def FrameTransportRight : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B}

  [TopologicalSpace (ULift.{u} (O r))]
  {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L}
  {F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
    g (fun _ => True) L H}
    (γ : PiecewiseSmoothPath S 0 1)
    {s t : Icc (0 : ℝ) 1} {p q : {_w : FrameTotal g // True}} (_h : FrameTransport C γ s t p q)
    (k : ULift.{u} (O r)),
  letI := F.topology
  FrameTransport C γ s t (F.bundle.action.act p k) (F.bundle.action.act q k)

end Specs.Geo0702.Holonomy.LeafRadialSection
