import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SmoothDeterminant
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SmoothLines
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCTwist

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

namespace Specs.Geo0702.Spin.SpinCClassification

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.LieBracketData
open _root_.P202.MetricData _root_.P202.ConnectionData
open _root_.Geo0702
open _root_.Geo0702.Bockstein.Spec (rho₂ beta)
open _root_.Geo0702.CircleBundles.Spec (LineClasses IsClassification ofLine)
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (CayleyGroupAtlas)
open Specs.Geo0702.Spin.FrameTransport Specs.Geo0702.Spin.Lifts
open Specs.Geo0702.Spin.SpinCLift Specs.Geo0702.Spin.SpinCTwist Specs.Geo0702.Spin.Twisting
open Specs.Geo0702.Spin.SmoothDeterminant (JointCoverAtlas)
open Specs.Geo0702.Spin.Lines
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.StiefelWhitney (w)
open Specs.Geo0702.Spin.TopologicalCriteria (H2 frameIdentification)

universe u v

/-- Existence of a smooth lift, the range of its determinant classes, and the
free transitive action by smooth Hermitian line twists on frame-marked classes. -/
def Classification : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (m + 1) .euclidean M) (g : RiemannianMetric S),
    letI := (tangentRealization S).space.topology
    ∀ (o : TangentOrientation S)
      (B : MetricBundle.UnderlyingMetricBundle (tangentBundle S) g)
      (C : SpinStructureData.SpinCover (m + 1))
      {LH : SmoothManifold (Specs.Geo0702.Core.OrthogonalGroup.dim (m + 1))
        .euclidean (FrameGroup.{u} (m + 1))}
      {HH : LieGroupStructure LH} (F : OrientedFrameBundle g o LH HH)
      {LG : SmoothManifold (SpinCSpec.Dim (m + 1)) .euclidean (SpinCGroup.{u} (m + 1))}
      (GG : LieGroupStructure LG) (K : JointCoverAtlas C.rank (frameIdentification C) LH LG),
    letI := F.topology
    let w₂ := w B.val 2 (by decide) C.rank
    let e := frameIdentification C
    let Lift := fun (Q : Type u) (t : TopologicalSpace Q) =>
      letI := t; SmoothStructure C.rank e F.bundle LG GG Q
    let Classes := SmoothMarkedIsoClass (frameProjection C.rank e) F.bundle LG GG
    ((∃ (Q : Type u) (t : TopologicalSpace Q), Nonempty (Lift Q t)) ↔
      beta (TopCat.of M) w₂ = 0) ∧
    ∃ (c : LineClasses M → H2 M),
      IsClassification.{u,u} (X := TopCat.of M) c ∧
      (∀ {Q : Type u} [t : TopologicalSpace Q] (A : Lift Q t),
        ∃ T : SmoothHermitianLine S (↥A.bundle.charts),
          DeterminantPresentation A.bundle.toPrincipalBundle T.toUnitTransitions ∧
            rho₂ (TopCat.of M) (c (ofLine T.toUnitTransitions)) = w₂) ∧
      (∀ d : H2 M,
        (∃ (Q : Type u) (t : TopologicalSpace Q) (A : Lift Q t)
          (T : SmoothHermitianLine S (↥A.bundle.charts)),
            DeterminantPresentation A.bundle.toPrincipalBundle T.toUnitTransitions ∧
              c (ofLine T.toUnitTransitions) = d) ↔ rho₂ (TopCat.of M) d = w₂) ∧
      ∃ act : MulAction (Multiplicative (H2 M)) Classes,
        (∀ a b, ∃! x, act.smul x a = b) ∧
        ∀ {Q : Type u} [t : TopologicalSpace Q] (A : Lift Q t) {J : Type u}
          (L : SmoothHermitianLine S J) (U : SmoothUnitFrameBundle L K.unitManifold K.unitGroup),
          ∃ A' : SmoothStructure C.rank e F.bundle LG GG
            (ContractTotal (centralCircle (m + 1)) A.bundle.toPrincipalBundle U.val.toPrincipalBundle),
            IsSmoothTwist (centralCircle (m + 1)) U.val A A' ∧
            smoothLiftClass A' = act.smul
              (Multiplicative.ofAdd (c (ofLine L.toUnitTransitions))) (smoothLiftClass A)

/-- The manifold hypotheses supply the frames and a joint covering atlas. -/
def GeometricData : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (m + 1) .euclidean M) (g : RiemannianMetric S)
    (o : TangentOrientation S) (_hn : 2 ≤ m + 1),
    letI := (tangentRealization S).space.topology
    ∃ (_B : MetricBundle.UnderlyingMetricBundle (tangentBundle S) g)
      (C : SpinStructureData.SpinCover (m + 1))
      (LH : SmoothManifold (Specs.Geo0702.Core.OrthogonalGroup.dim (m + 1))
        .euclidean (FrameGroup.{u} (m + 1)))
      (HH : LieGroupStructure LH) (_F : OrientedFrameBundle g o LH HH)
      (LG : SmoothManifold (SpinCSpec.Dim (m + 1)) .euclidean (SpinCGroup.{u} (m + 1)))
      (_GG : LieGroupStructure LG), Nonempty (JointCoverAtlas C.rank (frameIdentification C) LH LG)

/-- In the defining quotient the determinant is the squared circle coordinate. -/
def DeterminantCharacter : Prop :=
  ∀ (n : ℕ) (s : _root_.Geo0702.CliffordSpec.SpinGroup n) (z : Circle),
    determinantCharacter.{u} n ⟨SpinCSpec.classOf n (s, z)⟩ = ⟨z ^ 2⟩

/-- The isomorphism of determinant lines after a smooth twist is smooth and unitary. -/
abbrev DeterminantTwist : Prop := smoothDeterminantTwistType.{u,v}

end Specs.Geo0702.Spin.SpinCClassification
