import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ImmersedGroup

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.LeafAction

open Bundle _root_.Geo0702
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
  _root_.SmoothManifolds.LieBracketData
open P202.ConnectionData
open _root_.Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Holonomy.Accessible Specs.Geo0702.Holonomy.Horizontal
  Specs.Geo0702.Holonomy.ImmersedGroup

universe u v

/-- Each ambient right orbit map is injective. -/
def AmbientRightInjective : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    {g : SmoothFiberMetric B}
    [TopologicalSpace (ULift.{u} (O r))]
    {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
    {H : LieGroupStructure L}
    {F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
      g (fun _ => True) L H}
    (p : {p : FrameTotal g // True}),
    letI := F.topology
    Function.Injective (F.bundle.action.act p)

/-- The orbit dimension is the sum of the base and vertical dimensions. -/
def OrbitDimensionEqAddFiberDimension : Prop :=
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
    {ω : FrameConnection F C}
    (X : CoordinateLiftFamily F ω) (u₀ : {p : FrameTotal g // True})
    (D : @OrbitAtlas.Atlas _ {p : FrameTotal g // True} F.topology _ _ X.field u₀),
    Projection X u₀ D → n + (orbitDimension X u₀ - n) = orbitDimension X u₀

/-- The inclusion sends the pulled-back horizontal subspace onto the whole
ambient horizontal subspace at each orbit point. -/
def ImageOfHorizontalPreimage : Prop :=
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
    {ω : FrameConnection F C}
    (X : CoordinateLiftFamily F ω) (u₀ : {p : FrameTotal g // True})
    (D : @OrbitAtlas.Atlas _ {p : FrameTotal g // True} F.topology _ _ X.field u₀),
    letI := F.topology
    letI := D.topology
    ∀ q : OrbitPoints X u₀,
      let j := differential D.manifold F.bundle.totalManifold Subtype.val D.inclusion_smooth q
      ((horizontalSpace F.bundle ω.connection q.val).comap j).map j =
        horizontalSpace F.bundle ω.connection q.val

/-- The restriction of frame multiplication to the actual orbit and the
actual holonomy matrices is a smooth right action in the specified atlases.
It fixes the projection, is free and transitive on each fibre, and each
right orbit map has injective differential at every group element. -/
def LeafActionExists : Prop :=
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
    {ω : FrameConnection F C} [ConnectedSpace M]
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (X : CoordinateLiftFamily F ω) (u₀ : {p : FrameTotal g // True})
    (D : @OrbitAtlas.Atlas _ {p : FrameTotal g // True} F.topology _ _ X.field u₀)
    (K : FiberGroup hC X u₀ D),
    letI := F.topology
    letI := D.topology
    letI := K.topology
    ∃ A : RightAction K.subgroup (OrbitPoints X u₀),
      (∀ q a, (A.act q a).val = F.bundle.action.act q.val a.val) ∧
      (∀ q a, F.bundle.proj (A.act q a).val = F.bundle.proj q.val) ∧
      (∀ q q', F.bundle.proj q.val = F.bundle.proj q'.val → ∃! a, A.act q a = q') ∧
      (∀ R : PrincipalProduct (c := .euclidean) D.manifold K.manifold,
        IsSmoothMap R.manifold D.manifold (fun z => A.act z.1 z.2)) ∧
      (∀ q, ∃ hf : IsSmoothMap K.manifold D.manifold (A.act q),
        ∀ a, Function.Injective (differential K.manifold D.manifold (A.act q) hf a))

end Specs.Geo0702.Holonomy.LeafAction
