import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ModelObstruction
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.D03TopologicalSpin

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace Specs.Geo0702.Spin.CWSpin

open TopologicalSpace
open SmoothManifolds.AtlasData SmoothManifolds.LieBracketData
open P202.MetricData P202.ConnectionData
open Geo0702.Spin.Nerve (nerve vertexStar)
open Geo0702.SpinCoverSpec Geo0702.DoubleObstruction.Spec
open Geo0702.SpinStructureData (SpinCover TopologicalSpinStructure)
open Geo0702.Augmentation.Spec (GoodCover)
open P202Specs.SmallChainHomology (OpenCover)
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Spin.FrameTransport
open Specs.Geo0702.Spin.Lifts
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.StiefelWhitney (w)
open Specs.Geo0702.Spin.TopologicalSpin
open Specs.Geo0702.Spin.SignBundles (H1)
open Specs.Geo0702.Spin.Twisting (liftClass)

universe u

/-- Spin on the metric tangent frames and their pullback to the nerve model.
The comparison on marked classes uses pullback and a frame isomorphism. -/
def Classification : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (m + 1) .euclidean M) (g : RiemannianMetric S),
    letI := (tangentRealization S).space.topology
    letI := S.topologicalManifold.hausdorff
    letI := S.topologicalManifold.secondCountable
    letI := SmoothManifolds.TopologicalManifold.regularSpace S.topologicalManifold
    letI : MetrizableSpace M := inferInstance
    letI := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
    ∀ (o : TangentOrientation S)
      (B : MetricBundle.UnderlyingMetricBundle (tangentBundle S) g)
      {L : SmoothManifold (MatrixGroup.dim (m + 1)) .euclidean (SO.{u} (m + 1))}
      {J : LieGroupStructure L} (F : OrientedFrameBundle g o L J)
      (C : SpinCover (m + 1))
      {ι : Type u} [LinearOrder ι] (U : Geo0702.Spin.Nerve.OpenCover M ι),
    let K := nerve U.sets
    let X := K.Realization
    ∀ (f : C(M, X)) (h : C(X, M)),
      (h.comp f).Homotopic (ContinuousMap.id M) →
      (f.comp h).Homotopic (ContinuousMap.id X) →
    letI := F.topology
    let P := F.bundle.toPrincipalBundle
    let P' := pullback P h h.continuous
    let P'' := pullback P' f f.continuous
    let wf := w B.val 2 (by decide) C.rank
    let wh := Geo0702.Cohomology.Spec.pullback (ZMod 2) (TopCat.ofHom h) 2 wf
    let f₁ := Geo0702.Cohomology.Spec.pullback (ZMod 2) (TopCat.ofHom f) 1
    let h₁ := Geo0702.Cohomology.Spec.pullback (ZMod 2) (TopCat.ofHom h) 1
    ∃ (D : CentralDoubleCover (C.hom : Spin.{u} (m + 1) →* SO.{u} (m + 1)))
      (i : Signs.{u} →* Spin.{u} (m + 1))
      (V : OpenCover (TopCat.of X) ι) (hmet : MetrizableSpace X)
      (hpath : LocallyPathConnectedSpace X)
      (α : Type u) (ord : LinearOrder α) (W : OpenCover (TopCat.of M) α),
      letI := hmet
      letI := hpath
      letI := ord
      IsSignInclusion D i ∧
      V.sets = vertexStar K ∧ GoodCover V ∧ GoodCover W ∧
      IsObstruction D P W wf ∧ IsObstruction D P' V wh ∧
      ((∃ (Q : Type u) (t : TopologicalSpace Q), letI := t
          Nonempty (TopologicalSpinStructure C P Q)) ↔ wf = 0) ∧
      ((∃ (Q : Type u) (t : TopologicalSpace Q), letI := t
          Nonempty (TopologicalSpinStructure C P' Q)) ↔ wh = 0) ∧
      (wf = 0 ↔ wh = 0) ∧
      Function.LeftInverse h₁ f₁ ∧ Function.RightInverse h₁ f₁ ∧
      Nonempty (PrincipalIso P'' P) ∧
      ∃ (a : MulAction (Multiplicative (H1 M)) (MarkedIsoClass C.hom P))
        (b : MulAction (Multiplicative (H1 X)) (MarkedIsoClass C.hom P'))
        (H : MarkedIsoClass C.hom P → MarkedIsoClass C.hom P'),
        ActsByTwisting i a ∧ ActsByTwisting i b ∧
        (∀ x y, ∃! k, a.smul k x = y) ∧ (∀ x y, ∃! k, b.smul k x = y) ∧
        Function.Bijective H ∧
        (∀ {Q : Type u} [TopologicalSpace Q] (A : MarkedLift C.hom P Q),
          H (liftClass A) = liftClass (pullbackLift A h h.continuous)) ∧
        (∀ k : H1 M, ∀ x,
          H (a.smul (Multiplicative.ofAdd k) x) =
            b.smul (Multiplicative.ofAdd (h₁ k)) (H x)) ∧
        ∀ j : PrincipalIso P'' P,
          ∃ G : MarkedIsoClass C.hom P' → MarkedIsoClass C.hom P,
            Function.Bijective G ∧
            (∀ {Q : Type u} [TopologicalSpace Q] (A : MarkedLift C.hom P' Q),
              G (liftClass A) = liftClass (changeMarking (pullbackLift A f f.continuous) j)) ∧
            ∀ k : H1 X, ∀ x,
              G (b.smul (Multiplicative.ofAdd k) x) =
                a.smul (Multiplicative.ofAdd (f₁ k)) (G x)

end Specs.Geo0702.Spin.CWSpin
