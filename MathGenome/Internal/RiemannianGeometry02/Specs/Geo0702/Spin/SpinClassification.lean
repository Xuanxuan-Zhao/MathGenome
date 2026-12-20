import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.D03TopologicalSpin
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.FrameTransport
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.StiefelWhitney
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.MetricFrames

set_option autoImplicit false

namespace Specs.Geo0702.Spin.SpinClassification

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.LieBracketData
open P202.MetricData P202.ConnectionData
open Geo0702.SpinStructureData Geo0702.DoubleObstruction.Spec
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Spin.Lifts Specs.Geo0702.Spin.Twisting
open Specs.Geo0702.Spin.TopologicalSpin Specs.Geo0702.Spin.SignBundles
open Specs.Geo0702.Spin.OrientationClass (w1)
open Specs.Geo0702.Spin.StiefelWhitney (w)
open Specs.Geo0702.Spin.FrameTransport (TangentOrientation)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)

universe u

/-- Existence and the action on smooth marked isomorphism classes for the actual
oriented metric tangent frames. The sign representing a cohomology class acts
by the smooth contracted product. -/
def Classification : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (m + 1) .euclidean M) (g : RiemannianMetric S)
    (o : TangentOrientation S) (C : SpinCover (m + 1))
    (D : SmoothSpinCover.{u} C) (F : OrientedFrames D g o),
    letI := (tangentRealization S).space.topology
    letI := F.frames.topology
    let P := F.frames.bundle
    Nonempty (MetricBundle.UnderlyingMetricBundle (tangentBundle S) g) ∧
    (∀ {Q : Type u} [TopologicalSpace Q]
      (L : SmoothMarkedLift C.hom P D.manifold D.group Q),
      ∀ p, IsEvenlyCovered L.mark p (Fin 2)) ∧
    ∀ B : MetricBundle.UnderlyingMetricBundle (tangentBundle S) g,
      let SpinExists := ∃ (Q : Type u) (t : TopologicalSpace Q), letI := t
        Nonempty (SpinStructure F Q)
      (SpinExists ↔ w B.val 2 (by decide) C.rank = 0) ∧
      (SpinExists →
        ∃ (q : CentralDoubleCover (C.hom : Spin.{u} (m + 1) →* SO.{u} (m + 1)))
          (i : Signs.{u} →* Spin.{u} (m + 1))
          (K : SmoothManifold 0 .euclidean Signs.{u}) (J : LieGroupStructure K)
          (a : MulAction (Multiplicative (H1 M)) (SmoothMarkedIsoClass C.hom P D.manifold D.group)),
          IsSignInclusion q i ∧
          (∀ k : H1 M, ∃ (E : Type u) (t : TopologicalSpace E),
            letI := t
            ∃ T : SmoothPrincipalBundle S K J E, w1 T.toPrincipalBundle = k) ∧
          (∀ {Q E : Type u} [TopologicalSpace Q] [TopologicalSpace E]
            (L : SmoothMarkedLift C.hom P D.manifold D.group Q)
            (T : SmoothPrincipalBundle S K J E),
            ∃ A : SmoothMarkedLift C.hom P D.manifold D.group
                (ContractTotal i L.bundle.toPrincipalBundle T.toPrincipalBundle),
              IsSmoothTwist i T L A) ∧
          (∀ {Q E : Type u} [TopologicalSpace Q] [TopologicalSpace E]
            (L : SmoothMarkedLift C.hom P D.manifold D.group Q)
            (T : SmoothPrincipalBundle S K J E)
            (A : SmoothMarkedLift C.hom P D.manifold D.group
              (ContractTotal i L.bundle.toPrincipalBundle T.toPrincipalBundle)),
            IsSmoothTwist i T L A →
            smoothLiftClass A =
              a.smul (Multiplicative.ofAdd (w1 T.toPrincipalBundle)) (smoothLiftClass L)) ∧
          (∀ x y, ∃! k, a.smul k x = y))

/-- The metric comparison used on the oriented orthonormal frame bundle. -/
abbrev MetricComparison : Prop := Specs.Geo0702.Spin.MetricFrames.tangentMetricFrameIsoType.{u}

end Specs.Geo0702.Spin.SpinClassification
