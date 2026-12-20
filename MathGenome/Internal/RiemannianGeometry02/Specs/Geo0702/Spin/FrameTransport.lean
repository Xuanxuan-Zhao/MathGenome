import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Frames
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.SmoothMetrics
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.HomotopyTransport
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.MarkedLift

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Spin.FrameTransport

open scoped Matrix
open Bundle
open Geo0702.FrameData
open Specs.Geo0702.Core.Frames
open Specs.Geo0702.Core.OrthogonalGroup (SO Mat dim)
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Spin.Lifts
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.LieBracketData
open P202.MetricData (RiemannianMetric tangentRealization pairing)

universe u
variable {M X : Type u} [TopologicalSpace M] [TopologicalSpace X]
variable {n : ℕ} {S : SmoothManifold n .euclidean M}

abbrev TangentOrientation (S : SmoothManifold n .euclidean M) :=
  BundleOrientation (tangentRealization S).space.bundle

abbrev OrientedFrameBundle (g : RiemannianMetric S) (o : TangentOrientation S)
    (L : SmoothManifold (dim n) .euclidean (ULift.{u} (SO n))) (H : LieGroupStructure L) :=
  FramePrincipal (B := (tangentRealization S).space.bundle)
    (fun h : ULift.{u} (SO n) => (h.down : Mat n)) g (IsPositiveFrame o) L H

/-- The topological pullback of the tangent total space with its canonical topology. -/
abbrev PulledTangent (S : SmoothManifold n .euclidean M) (f : X → M) :=
  {z : X × TotalSpace (Euclidean n) (TangentSpace S) // f z.1 = z.2.proj}

/-- A continuous, fiberwise linear isometry preserving the specified orientations. -/
structure OrientedMetricTransport (g : RiemannianMetric S) (o : TangentOrientation S)
    (f : M → M) where
  fiber : ∀ x, TangentSpace S (f x) ≃ₗ[ℝ] TangentSpace S x
  metric : ∀ x v w, pairing g x (fiber x v) (fiber x w) = pairing g (f x) v w
  orientation : ∀ x, Orientation.map (Fin n) (fiber x) (o.fiber (f x)) = o.fiber x
  total : PulledTangent S f ≃ₜ TotalSpace (Euclidean n) (TangentSpace S)
  total_apply : ∀ x v, total ⟨(x, ⟨f x, v⟩), rfl⟩ = ⟨x, fiber x v⟩

variable {H K P Q : Type u} [Group H] [Group K]
  [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace P] [TopologicalSpace Q]

/-- The canonical total space for a pair of markings over the same point. -/
abbrev PairedTotal (P₀ : PrincipalBundle H M P) (Q₀ : PrincipalBundle K M Q) :=
  {z : P × Q // P₀.proj z.1 = Q₀.proj z.2}

/-- Principal bundle on the actual fiber product with the componentwise action. -/
structure PairedBundle (P₀ : PrincipalBundle H M P) (Q₀ : PrincipalBundle K M Q) where
  bundle : PrincipalBundle (H × K) M (PairedTotal P₀ Q₀)
  proj : ∀ p, bundle.proj p = P₀.proj p.val.1
  act : ∀ p k, (bundle.action.act p k).val =
    (P₀.action.act p.val.1 k.1, Q₀.action.act p.val.2 k.2)

def pullbackOrientedFramesType : Prop :=
  ∀ {n : ℕ} {M X : Type u} [TopologicalSpace M] [TopologicalSpace X]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (o : TangentOrientation S)
    {L : SmoothManifold (dim n) .euclidean (ULift.{u} (SO n))} {J : LieGroupStructure L}
    (F : OrientedFrameBundle g o L J) (h : C(X, M)),
    letI := F.topology
    let C := pullback F.bundle.toPrincipalBundle h h.continuous
    ∃ t : TopologicalSpace (PulledFrames (B := (tangentRealization S).space.bundle)
        g (IsPositiveFrame o) h),
      letI := t
      ∃ (B : PrincipalBundle (ULift.{u} (SO n)) X
        (PulledFrames g (IsPositiveFrame o) h)) (e : PrincipalIso C B),
        (∀ p, B.proj p = p.1) ∧
        (∀ p z, HEq ((e.toHomeomorph p).2.val.val z) (p.val.2.val.2.val z)) ∧
        ∀ p k z, HEq ((B.action.act p k).2.val.val z) (p.2.val.val ((k.down : Mat n) *ᵥ z))

/-- The same principal transport induces the isometry on evaluated frame vectors. -/
def frameAndTangentTransportType : Prop :=
  ∀ {n : ℕ} {M X : Type u} [TopologicalSpace M] [TopologicalSpace X]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (o : TangentOrientation S)
    {L : SmoothManifold (dim n) .euclidean (ULift.{u} (SO n))} {J : LieGroupStructure L}
    (F : OrientedFrameBundle g o L J) (f : C(M, X)) (h : C(X, M)),
    (h.comp f).Homotopic (ContinuousMap.id M) →
    letI := F.topology
    let C := F.bundle.toPrincipalBundle
    ∃ (e : PrincipalIso (pullback C (h.comp f) (h.comp f).continuous) C)
      (T : OrientedMetricTransport g o (h.comp f)),
      ∀ (p : PullbackTotal C (h.comp f)) z,
        HEq (T.fiber p.val.1
          (cast (congrArg (TangentSpace S) (p.property.trans (F.projection p.val.2))).symm
            (p.val.2.val.2.val z)))
          ((e.toHomeomorph p).val.2.val z)

def markedLiftTransferType : Prop :=
  ∀ {G H M X P : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace P]
    {n : ℕ} (_S : SmoothManifold n .euclidean M)
    (P₀ : PrincipalBundle H M P) (κ : G →* H) (f : C(M, X)) (h : C(X, M)),
    (h.comp f).Homotopic (ContinuousMap.id M) →
    (Nonempty (LiftObject κ P₀) ↔ Nonempty (LiftObject κ (pullback P₀ h h.continuous)))

/-- Pullback in both directions for the actual pair of a frame and a circle
marking. The statement also permits any other principal group for the second marking. -/
def pairedLiftTransferType : Prop :=
  ∀ {G H K M X P Q : Type u} [Group G] [Group H] [Group K]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]
    {n : ℕ} (_S : SmoothManifold n .euclidean M)
    (P₀ : PrincipalBundle H M P) (Q₀ : PrincipalBundle K M Q)
    (B : PairedBundle P₀ Q₀) (κ : G →* H) (χ : G →* K)
    (f : C(M, X)) (h : C(X, M)),
    (h.comp f).Homotopic (ContinuousMap.id M) →
    ∃ (B' : PairedBundle (pullback P₀ h h.continuous) (pullback Q₀ h h.continuous))
      (j : PrincipalIso (pullback B.bundle h h.continuous) B'.bundle)
      (eP : PrincipalIso (pullback P₀ (h.comp f) (h.comp f).continuous) P₀)
      (eQ : PrincipalIso (pullback Q₀ (h.comp f) (h.comp f).continuous) Q₀)
      (e : PrincipalIso (pullback B.bundle (h.comp f) (h.comp f).continuous) B.bundle),
      (∀ p, (j.toHomeomorph p).val.1.val = (p.val.1, p.val.2.val.1) ∧
        (j.toHomeomorph p).val.2.val = (p.val.1, p.val.2.val.2)) ∧
      (∀ p (a : PullbackTotal P₀ (h.comp f)) (b : PullbackTotal Q₀ (h.comp f)),
        a.val = (p.val.1, p.val.2.val.1) → b.val = (p.val.1, p.val.2.val.2) →
        (e.toHomeomorph p).val = (eP.toHomeomorph a, eQ.toHomeomorph b)) ∧
      (Nonempty (LiftObject (κ.prod χ) B.bundle) ↔ Nonempty (LiftObject (κ.prod χ) B'.bundle))

def pairedBundleExistsType : Prop :=
  ∀ {H K M P Q : Type u} [Group H] [Group K]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M]
    [TopologicalSpace P] [TopologicalSpace Q]
    (P₀ : PrincipalBundle H M P) (Q₀ : PrincipalBundle K M Q),
    Nonempty (PairedBundle P₀ Q₀)

end Specs.Geo0702.Spin.FrameTransport
