import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CWEquiv
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.D03CWSpin
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.TopologicalCriteria

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace Specs.Geo0702.Spin.CWClassification

open TopologicalSpace
open SmoothManifolds.AtlasData SmoothManifolds.LieBracketData
open P202.MetricData P202.ConnectionData
open Geo0702.Spin.Nerve (nerve vertexStar)
open Geo0702.SpinCoverSpec Geo0702.DoubleObstruction.Spec
open Geo0702.SpinStructureData (SpinCover)
open Geo0702.Augmentation.Spec (GoodCover)
open Geo0702.CircleBundles.Spec (LineClasses IsClassification ofLine)
open Geo0702.Bockstein.Spec (rho₂ beta)
open P202Specs.SmallChainHomology (OpenCover)
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Spin.FrameTransport
open Specs.Geo0702.Spin.Lifts
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.StiefelWhitney (w)
open Specs.Geo0702.Spin.TopologicalCriteria
open Specs.Geo0702.Spin.SpinCLift (DeterminantPresentation)
open Specs.Geo0702.Spin.Lines (HermitianLine)
open Specs.Geo0702.Spin.Twisting (liftClass)

universe u

abbrev NerveModel : Prop := Geo0702.Spin.CWEquiv.Expected.existsNerveModel.{u}

abbrev SpinClassification : Prop := Specs.Geo0702.Spin.CWSpin.Classification.{u}

/-- An integral class represented by the determinant of this marked lift. -/
def HasDeterminantClass {Y P Q : Type u}
    [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    {n : ℕ} {C : SpinCover n}
    {B : PrincipalBundle (SpinCLift.FrameGroup.{u} n) Y P}
    (c : LineClasses Y → H2 Y) (A : TopologicalCriteria.SpinCLift C B Q) (d : H2 Y) : Prop :=
  ∃ L : HermitianLine Y (↥A.bundle.charts),
    DeterminantPresentation A.bundle L ∧ c (ofLine L) = d

/-- The two oriented frame models have the same Spin-c lifting criterion.
The map to the model is pullback, and the return map is pullback with
the marking changed by the chosen principal frame isomorphism. -/
def SpinCClassification : Prop :=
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
      {L : SmoothManifold (MatrixGroup.dim (m + 1)) .euclidean
        (SpinCLift.FrameGroup.{u} (m + 1))}
      {J : LieGroupStructure L} (F : OrientedFrameBundle g o L J)
      (C : SpinCover (m + 1))
      {ι : Type u} [LinearOrder ι] (U : Geo0702.Spin.Nerve.OpenCover M ι),
    let X := (nerve U.sets).Realization
    ∀ (f : C(M, X)) (h : C(X, M)),
      (h.comp f).Homotopic (ContinuousMap.id M) →
      (f.comp h).Homotopic (ContinuousMap.id X) →
    letI := F.topology
    let P := F.bundle.toPrincipalBundle
    let P' := pullback P h h.continuous
    let P'' := pullback P' f f.continuous
    let wM := w B.val 2 (by decide) C.rank
    let wX := Geo0702.Cohomology.Spec.pullback (ZMod 2) (TopCat.ofHom h) 2 wM
    let f₂ := Geo0702.Cohomology.Spec.pullback ℤ (TopCat.ofHom f) 2
    let h₂ := Geo0702.Cohomology.Spec.pullback ℤ (TopCat.ofHom h) 2
    (Geo0702.Cohomology.Spec.pullback ℤ (TopCat.ofHom h) 3 (beta (TopCat.of M) wM) =
      beta (TopCat.of X) wX) ∧
    (beta (TopCat.of M) wM = 0 ↔ beta (TopCat.of X) wX = 0) ∧
    ((∃ (Q : Type u) (t : TopologicalSpace Q), letI := t
        Nonempty (TopologicalCriteria.SpinCLift C P Q)) ↔ beta (TopCat.of M) wM = 0) ∧
    ((∃ (Q : Type u) (t : TopologicalSpace Q), letI := t
        Nonempty (TopologicalCriteria.SpinCLift C P' Q)) ↔ beta (TopCat.of X) wX = 0) ∧
    Function.LeftInverse h₂ f₂ ∧ Function.RightInverse h₂ f₂ ∧
    Nonempty (PrincipalIso P'' P) ∧
    ∃ (cM : LineClasses M → H2 M) (cX : LineClasses X → H2 X)
      (a : MulAction (Multiplicative (H2 M)) (SpinCClasses C P))
      (b : MulAction (Multiplicative (H2 X)) (SpinCClasses C P'))
      (H : SpinCClasses C P → SpinCClasses C P'),
      IsClassification.{u,u} (X := TopCat.of M) cM ∧
      IsClassification.{u,u} (X := TopCat.of X) cX ∧
      (∀ d : H2 M, (∃ (Q : Type u) (t : TopologicalSpace Q), letI := t
        ∃ A : TopologicalCriteria.SpinCLift C P Q, HasDeterminantClass cM A d) ↔
        rho₂ (TopCat.of M) d = wM) ∧
      (∀ d : H2 X, (∃ (Q : Type u) (t : TopologicalSpace Q), letI := t
        ∃ A : TopologicalCriteria.SpinCLift C P' Q, HasDeterminantClass cX A d) ↔
        rho₂ (TopCat.of X) d = wX) ∧
      CircleActs C P cM a ∧ CircleActs C P' cX b ∧
      (∀ x y, ∃! k, a.smul k x = y) ∧ (∀ x y, ∃! k, b.smul k x = y) ∧
      Function.Bijective H ∧
      (∀ {Q : Type u} [TopologicalSpace Q] (A : TopologicalCriteria.SpinCLift C P Q),
        H (liftClass A) = liftClass (pullbackLift A h h.continuous)) ∧
      (∀ k : H2 M, ∀ x,
        H (a.smul (Multiplicative.ofAdd k) x) =
          b.smul (Multiplicative.ofAdd (h₂ k)) (H x)) ∧
      (∀ {Q : Type u} [TopologicalSpace Q] (A : TopologicalCriteria.SpinCLift C P Q)
        (d : H2 M), HasDeterminantClass cM A d →
        HasDeterminantClass cX (pullbackLift A h h.continuous) (h₂ d)) ∧
      ∀ j : PrincipalIso P'' P,
        ∃ G : SpinCClasses C P' → SpinCClasses C P,
          Function.Bijective G ∧
          (∀ {Q : Type u} [TopologicalSpace Q] (A : TopologicalCriteria.SpinCLift C P' Q),
            G (liftClass A) = liftClass (changeMarking (pullbackLift A f f.continuous) j)) ∧
          (∀ k : H2 X, ∀ x,
            G (b.smul (Multiplicative.ofAdd k) x) =
              a.smul (Multiplicative.ofAdd (f₂ k)) (G x)) ∧
          ∀ {Q : Type u} [TopologicalSpace Q] (A : TopologicalCriteria.SpinCLift C P' Q)
            (d : H2 X), HasDeterminantClass cX A d →
            HasDeterminantClass cM (changeMarking (pullbackLift A f f.continuous) j) (f₂ d)

end Specs.Geo0702.Spin.CWClassification
