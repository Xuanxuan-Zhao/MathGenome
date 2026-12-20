import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Horizontal
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Transport

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.HorizontalPaths

open Set Bundle
open _root_.Geo0702 (PiecewiseSmoothPath)
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.LieBracketData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.PathIntegrationData
open P202.ConnectionData P202.CurveConnectionData
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim CayleyGroupAtlas)
open Specs.Geo0702.Holonomy.Horizontal
open Specs.Geo0702.Core.TransportData
open Specs.Geo0702.Core.Transport (SmoothFamilyPiece HasSmoothExtensionAt)
open scoped Matrix

universe u v z

section Geometry

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}
  (F : FramePrincipal A g carrier L H) {C : Connection B} (ω : FrameConnection F C)
  {l h : ℝ}

local notation "P" => {p : FrameTotal g // carrier p}

/-- A continuous frame path with horizontal velocities on each closed smooth
piece. A common endpoint is tested with each piece's own derivative. -/
def HorizontalOn (hab : l ≤ h) (d : Subdivision l h) (c : Icc l h → P) : Prop :=
  letI := F.topology
  let f := IccExtend hab c
  Continuous c ∧ ∀ i < d.count,
    SmoothOnInterval F.bundle.totalManifold f (d.point i) (d.point (i + 1)) ∧
    ∀ t ∈ Icc (d.point i) (d.point (i + 1)),
      ∃ w : TangentSpace F.bundle.totalManifold (f t),
        HasVelocityWithinAt F.bundle.totalManifold f (Icc (d.point i) (d.point (i + 1))) t w ∧
        w ∈ horizontalSpace F.bundle ω.connection (f t)

/-- Express the frame of the lift in the fiber of the indicated base path. -/
def evalOver (γ : PiecewiseSmoothPath S l h) (c : Icc l h → P)
    (hc : ∀ t, (c t).val.1 = γ t) (t : Icc l h) (x : Euclidean r) : E (γ t) :=
  fiberCastValue (hc t) ((c t).val.2.val x)

/-- The covariant derivatives of the columns characterize a horizontal velocity. -/
def HorizontalVelocity : Prop :=
  letI := F.topology
  ∀ {c : ℝ → P} {J : Set ℝ} {t : ℝ}, t ∈ J → UniqueDiffWithinAt ℝ J t →
    ∀ {w : TangentSpace F.bundle.totalManifold (c t)},
      HasVelocityWithinAt F.bundle.totalManifold c J t w →
      (w ∈ horizontalSpace F.bundle ω.connection (c t) ↔
        ∀ j : Fin r, covariantDerivativeWithin C (fun s => F.bundle.proj (c s))
          (fun s => frameColumn F (c s) j) J t = 0)

/-- Changing the initial frame on the right changes the transported
frame by the same action, at each time. -/
def LiftFrameChange : Prop :=
  letI := F.topology
  ∀ (γ : PiecewiseSmoothPath S l h) (s : Icc l h) (c : Icc l h → P)
    (hc : ∀ t, (c t).val.1 = γ t),
    (∀ t x, evalOver γ c hc t x = transportAtValue C γ s t (evalOver γ c hc s x)) →
    ∀ k : G,
      let c' := fun t => F.bundle.action.act (c t) k
      ∃ hc' : ∀ t, (c' t).val.1 = γ t,
        ∀ t x, evalOver γ c' hc' t x =
          transportAtValue C γ s t (evalOver γ c' hc' s x)

end Geometry

section Lifts

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  (g : SmoothFiberMetric B) (C : Connection B)

local notation "P" => {p : FrameTotal g // True}

/-- Work on the full orthonormal frame bundle. The lift is uniquely determined
on the closed interval, for any subdivision on which the base path is smooth.
The starting time may also be chosen inside the interval. -/
def HorizontalPathLift : Prop :=
  ∀ (Oatlas : CayleyGroupAtlas r (Matrix.orthogonalGroup (Fin r) ℝ))
    {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))} {H : LieGroupStructure L}
    (F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r)) g (fun _ => True) L H)
    (ω : FrameConnection F C),
    IsSmoothMap L Oatlas.manifold ULift.down →
    IsSmoothMap Oatlas.manifold L ULift.up →
    Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form →
    ∀ {l h : ℝ} (γ : PiecewiseSmoothPath S l h) (d : Subdivision l h),
      (∀ i < d.count, SmoothOnInterval S (IccExtend γ.ordered γ.toFun)
        (d.point i) (d.point (i + 1))) →
      ∀ (s : Icc l h) (e : MetricFrame (r := r) (g.form (γ s))),
      ∃ c : Icc l h → P, HorizontalOn F ω γ.ordered d c ∧
        ∃ hc : ∀ t, (c t).val.1 = γ t,
          (∀ t x, evalOver γ c hc t x = transportAtValue C γ s t (e.val x)) ∧
          ∀ c' : Icc l h → P, HorizontalOn F ω γ.ordered d c' →
            ∀ hc' : ∀ t, (c' t).val.1 = γ t,
              (∀ x, evalOver γ c' hc' s x = e.val x) → c' = c

/-- In arbitrary frames fixed right multiplication commutes with transport,
and all entries of the Gram matrix are preserved. -/
def TransportedFrames : Prop :=
  Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form →
  ∀ {l h : ℝ} (γ : PiecewiseSmoothPath S l h) (s : Icc l h)
    (e : Euclidean r ≃ₗ[ℝ] E (γ s)),
    ∃! f : (t : Icc l h) → Euclidean r ≃ₗ[ℝ] E (γ t),
      (∀ t x, f t x = transportAtValue C γ s t (e x)) ∧
      (∀ t x y, g.form (γ t) (f t x) (f t y) = g.form (γ s) (e x) (e y)) ∧
      ∀ (D : Euclidean r ≃ₗ[ℝ] Euclidean r) t x,
        (D.trans (f t)) x = transportAtValue C γ s t ((D.trans e) x)

/-- A constant base path has a constant lift, with the fibers identified
by the stated equalities. -/
def ConstantFrameLift : Prop :=
  ∀ {l h : ℝ} (γ : PiecewiseSmoothPath S l h) (s : Icc l h)
    (hp : ∀ t, γ t = γ s) (e : Euclidean r ≃ₗ[ℝ] E (γ s)) (t : Icc l h) (x : Euclidean r),
    fiberCastValue (hp t) (transportAtValue C γ s t (e x)) = e x

/-- Smooth dependence in frame coordinates on a fixed closed time piece,
jointly with the initial frame matrix in a bundle trivialization. -/
def SmoothFrameLifts : Prop :=
  ∀ {X : Type z} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l h : ℝ} (γ : X → PiecewiseSmoothPath S l h) (U : Set X), IsOpen U →
    ContinuousOn (fun q : X × Icc l h => γ q.1 q.2) (U ×ˢ univ) →
    ∀ {m : ℕ} (node : Fin (m + 2) → ℝ), Monotone node →
    node 0 = l → node (Fin.last (m + 1)) = h →
    (∀ i : Fin (m + 1), SmoothFamilyPiece γ U (node i.castSucc) (node i.succ)) →
    ∀ (s : Icc l h) (i : Fin (m + 1)) (j k : ι) (p : X), p ∈ U →
    ∀ t : Icc l h, (t : ℝ) ∈ Icc (node i.castSucc) (node i.succ) →
    γ p s ∈ B.baseSet j → γ p t ∈ B.baseSet k →
    ∀ D : Fin r → Euclidean r,
      HasSmoothExtensionAt
        (fun q : (X × ℝ) × (Fin r → Euclidean r) =>
          let path := γ q.1.1
          let τ := projIcc l h path.ordered q.1.2
          fun b : Fin r =>
            ((B.trivialization k) ⟨path τ, transportAtValue C path s τ
              ((B.trivialization j).symm (path s) (q.2 b))⟩).2)
        ((U ×ˢ Icc (node i.castSucc) (node i.succ)) ×ˢ univ) ((p, (t : ℝ)), D)

end Lifts
def HorizontalVelocityStatement : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
    {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
    {A : G → Mat r} {carrier : FrameTotal g → Prop}
    (F : FramePrincipal A g carrier L H) {C : Connection B} (conn : FrameConnection F C),
    HorizontalVelocity F conn

def LiftFrameChangeStatement : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
    {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
    {A : G → Mat r} {carrier : FrameTotal g → Prop}
    {C : Connection B} (F : FramePrincipal A g carrier L H) {l h : ℝ},
    LiftFrameChange (C := C) (l := l) (h := h) F

def HorizontalPathLiftStatement : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B), HorizontalPathLift g C

def TransportedFramesStatement : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B), TransportedFrames g C

def ConstantFrameLiftStatement : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (C : Connection B), ConstantFrameLift C

def SmoothFrameLiftsStatement : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (C : Connection B), SmoothFrameLifts.{u,v,z} C

end Specs.Geo0702.Holonomy.HorizontalPaths
