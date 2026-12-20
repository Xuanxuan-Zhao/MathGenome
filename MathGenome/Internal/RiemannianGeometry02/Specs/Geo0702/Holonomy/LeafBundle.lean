import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ImmersedGroup

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Specs.Geo0702.Holonomy.LeafBundle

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

/-- The coordinate ball of radius `ε` centred at `p` in `c`. -/
def coordinateBall (c : ModelChart n .euclidean M) (p : M) (ε : ℝ) : Set M :=
  c.source ∩ (fun x => (c x).val) ⁻¹' Metric.ball (c p).val ε

/-- The actual segment in the coordinates of `c`, pulled back to the base. -/
def IsRadialPath (c : ModelChart n .euclidean M) (p x : M)
    (γ : PiecewiseSmoothPath S 0 1) : Prop :=
  ∀ t : Icc (0 : ℝ) 1,
    γ t = c.symm ⟨(1 - t.val) • (c p).val + t.val • (c x).val, mem_univ _⟩

/-- Transport sends the first frame to the second between the given
parameters on the base path. -/
def FrameTransport (C : Connection B) (γ : PiecewiseSmoothPath S 0 1)
    (s t : Icc (0 : ℝ) 1) (p q : P) : Prop :=
  ∃ (hp : p.val.1 = γ s) (hq : q.val.1 = γ t),
    ∀ z : Euclidean r, fiberCastValue hq (q.val.2.val z) =
      transportAtValue C γ s t (fiberCastValue hp (p.val.2.val z))

/-- The principal bundle on the original orbit, equipped with the action
by the actual holonomy matrices and the restriction of the horizontal
distribution. Its charts include the radial trivializations. -/
structure LeafPrincipal (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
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
  horizontal : letI := F.topology
    letI := D.topology
    letI := K.topology
    ∃ (hj : IsSmoothMap bundle.totalManifold F.bundle.totalManifold Subtype.val)
      (conn : PrincipalConnection bundle),
      ∀ q, (horizontalSpace bundle conn q).map
        (differential bundle.totalManifold F.bundle.totalManifold Subtype.val hj q) =
          horizontalSpace F.bundle ω.connection q.val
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

/-- The accessible leaf carries the smooth principal bundle of full
holonomy with the subgroup topology from the fibre. -/
def LeafBundleExists : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B)
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form),
    ∃ (L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r)))
      (H : LieGroupStructure L)
      (F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
        g (fun _ => True) L H)
      (ω : FrameConnection F C) (X : CoordinateLiftFamily F ω),
      letI := F.topology
      ∀ u₀ : {p : FrameTotal g // True},
        ∃ D : OrbitAtlas.Atlas X.field u₀,
          LiftsHorizontalPaths X u₀ D ∧ HorizontalEndpoints X u₀ ∧
            Projection X u₀ D ∧ HolonomyFiber X u₀ hC ∧
            ∃ K : FiberGroup hC X u₀ D, Nonempty (LeafPrincipal hC X u₀ D K)

end Specs.Geo0702.Holonomy.LeafBundle
