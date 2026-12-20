import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LiftPlaques

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Specs.Geo0702.Holonomy.FramePullback

open Set Bundle
open Geo0701.Specs.UniversalDeck (Total projection)
open _root_.SmoothManifolds (ModelKind differential)
open SmoothManifolds.FrameData (VectorSmoothAt)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.CoveringData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.LieBracketData
open P202.ConnectionData
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Holonomy.Horizontal
open Specs.Geo0702.Holonomy.LiftPlaques (frameProjection)

universe u v

abbrev orthogonalMatrix {r : ℕ} (h : ULift.{u} (O r)) : Mat r := h.down

section Frame

local notation "FP(" r ", " g ", " L ", " H ")" =>
  (FramePrincipal (@orthogonalMatrix r) g (fun _ => True) L H)
local notation "P(" B ", " T ", " p ", " hp ")" =>
  (P202.PullbackData.bundle B T (projection p) hp)

/-- The actual orthonormal frames of the pulled bundle, with the same smooth
group and matrix action, form a smooth covering of the original frame bundle. -/
def ExistsPullbackFramePrincipal : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {p : M}
  {T : SmoothManifold n .euclidean (Total p)}
  {ι : Type v} {E : M → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L},
  ∀ (hπ : IsSmoothCovering T S (projection p)) (F : FP(r, g, L, H)),
    let P := P(B, T, p, hπ.2.1)
    letI := P.space.topology
    ∀ (g' : SmoothFiberMetric P.space.bundle)
      (hg : ∀ q, g'.form q = g.form (projection p q)),
      ∃ F' : FP(r, g', L, H),
        letI := F.topology
        letI := F'.topology
        let πF := frameProjection (hp := hπ.2.1) hg
        IsSmoothCovering F'.bundle.totalManifold F.bundle.totalManifold πF ∧
        ∀ q h, πF (F'.bundle.action.act q h) = F.bundle.action.act (πF q) h

/-- The frame projection is over the specified base projection. -/
def FrameProjectionBase : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {p : M}
  {T : SmoothManifold n .euclidean (Total p)}
  {ι : Type v} {E : M → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L},
  ∀ {hp : IsSmoothMap T S (projection p)},
    let P := P(B, T, p, hp)
    letI := P.space.topology
    ∀ {g' : SmoothFiberMetric P.space.bundle}
      (hg : ∀ q, g'.form q = g.form (projection p q)) (F : FP(r, g, L, H)) (F' : FP(r, g', L, H)),
      letI := F.topology
      letI := F'.topology
      ∀ q, F.bundle.proj (frameProjection (hp := hp) hg q) =
        projection p (F'.bundle.proj q)

/-- The differential of the frame projection respects the horizontal spaces
defined by the two actual connection forms. -/
def FrameProjectionHorizontal : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {p : M}
  {T : SmoothManifold n .euclidean (Total p)}
  {ι : Type v} {E : M → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L},
  ∀ {hp : IsSmoothMap T S (projection p)},
    let P := P(B, T, p, hp)
    letI := P.space.topology
    ∀ {g' : SmoothFiberMetric P.space.bundle}
      (hg : ∀ q, g'.form q = g.form (projection p q)) (F : FP(r, g, L, H)) (F' : FP(r, g', L, H))
      {C : Connection B} {C' : Connection P.space.bundle},
      P202.PullbackData.IsPullback B C (projection p) hp P C' →
      ∀ (ω : FrameConnection F C) (ω' : FrameConnection F' C'),
        (∀ (h : ULift.{u} (O r)) (i j : Fin r),
          VectorSmoothAt L.smoothStructure.val (fun k => orthogonalMatrix (r := r) k i j) h) →
        letI := F.topology
        letI := F'.topology
        let πF := frameProjection (hp := hp) hg
        ∀ (hf : IsSmoothMap F'.bundle.totalManifold F.bundle.totalManifold πF)
          (q : {q : FrameTotal g' // True})
          (v : TangentSpace F'.bundle.totalManifold q),
          v ∈ horizontalSpace F'.bundle ω'.connection q →
          differential F'.bundle.totalManifold F.bundle.totalManifold πF hf q v ∈
            horizontalSpace F.bundle ω.connection (πF q)

end Frame

section Differential

/-- Pointwise chain rule for the intrinsic differential. -/
def DifferentialCompApply : Prop :=
  ∀ {l m n : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {SX : SmoothManifold l a X} {SY : SmoothManifold m b Y} {SZ : SmoothManifold n c Z},
  ∀ {f : X → Y} {g : Y → Z} (hf : IsSmoothMap SX SY f) (hg : IsSmoothMap SY SZ g)
    (hgf : IsSmoothMap SX SZ (g ∘ f)) (x : X) (v : TangentSpace SX x),
    differential SX SZ (g ∘ f) hgf x v =
      differential SY SZ g hg (f x) (differential SX SY f hf x v)

/-- The pointwise chain rule on a commutative square, with transport along
the equality of the two target points. -/
def DifferentialCommutes : Prop :=
  ∀ {l m n : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {SX : SmoothManifold l a X} {SY : SmoothManifold m b Y} {SZ : SmoothManifold n c Z}
    {k : ℕ} {d : ModelKind} {Y' : Type u} [TopologicalSpace Y']
    {SY' : SmoothManifold k d Y'},
  ∀ {f : X → Y} {f' : X → Y'} {g : Y → Z} {g' : Y' → Z}
    (hf : IsSmoothMap SX SY f) (hf' : IsSmoothMap SX SY' f')
    (hg : IsSmoothMap SY SZ g) (hg' : IsSmoothMap SY' SZ g')
    (h : ∀ x, g (f x) = g' (f' x)) (x : X) (v : TangentSpace SX x),
    (h x ▸ differential SY SZ g hg (f x) (differential SX SY f hf x v)) =
      differential SY' SZ g' hg' (f' x) (differential SX SY' f' hf' x v)

end Differential

end Specs.Geo0702.Holonomy.FramePullback
