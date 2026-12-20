import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Geodesics
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.SecondVariation

set_option autoImplicit false

namespace Specs.Geo0702.Core.SegmentExtension

open Set
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.CurvatureData
  P202.GeodesicData P202.LeviCivitaData P202.MetricData P202.SecondVariationData
open Specs.Geo0702.Core.Geodesics

universe u

/-- The extension matches the original positions and the intrinsic within-interval
velocities, including at both endpoints. -/
def AffineSegmentExtends : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (c : ℝ → M) {a b : ℝ},
    a < b → IsAffineGeodesicSegment C c a b →
    ∃ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
      Icc a b ⊆ I.carrier ∧ IsGeodesicOn S C I.carrier q ∧
      EqOn q (fun t => ⟨c t, segmentTangent S c a b t⟩) (Icc a b)

/-- Closed-interval solutions, with their one-sided first derivatives, are
precisely the restrictions of open-interval solutions with their first derivatives. -/
def JacobiJetExtends : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (_hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (_hR : RepresentsCurvature C R)
    (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C I.carrier q) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ I.carrier)
    (J V : (t : Icc a b) → TangentSpace S (q t.val).1),
    (restrictSegmentValue C I q hq hab hsub).IsJacobiJet R J V ↔
      ∃ Jₒ Vₒ : (t : ℝ) → TangentSpace S (q t).1,
        (∀ t ∈ I.carrier,
          HasCovariantDerivativeAt C (fun s => (q s).1) Jₒ t (Vₒ t) ∧
          HasCovariantDerivativeAt C (fun s => (q s).1) Vₒ t
            (-(R.val (q t).1 (Jₒ t) (q t).2 (q t).2))) ∧
        ∀ t : Icc a b, Jₒ t.val = J t ∧ Vₒ t.val = V t

end Specs.Geo0702.Core.SegmentExtension
