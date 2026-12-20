import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.AffineGeodesics
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.TransportData

set_option autoImplicit false

namespace Specs.Geo0702.Causal.PseudoIVP

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.MaximalFlowData
open _root_.P202.ConnectionData _root_.P202.GeodesicData
open _root_.P202.LeviCivitaData (IsTorsionFree)
open _root_.Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open _root_.Geo0701.PseudoKoszul.Specs (koszulRHS)
open _root_.Geo0702 (PiecewiseSmoothPath)
open _root_.D13Unified (OpenTimeInterval)
open Specs.Geo0702.Causal.Conventions
open Specs.Geo0702.Core.TransportData (transportAtValue)
open Set

universe u

def LeviCivitaType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoRiemannianMetric S),
    ∃! C : Connection (tangentBundle S),
      IsTorsionFree C ∧ _root_.Geo0702.BundleData.IsMetricCompatible C g.toPseudoMetric.form

def KoszulType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoRiemannianMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita g.toPseudoMetric C →
    ∀ (X Y Z : Field S) (p : M),
      2 * g.toPseudoMetric.form p ((C.cov X Y).val p) (Z.val p) =
        koszulRHS g.toPseudoMetric X Y Z p

/-- The times may lie in different smooth pieces and may include the corners. -/
def ParallelTransportType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoRiemannianMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita g.toPseudoMetric C →
    ∀ {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b)
      (x y : TangentSpace S (γ s)),
      g.toPseudoMetric.form (γ t) (transportAtValue C γ s t x) (transportAtValue C γ s t y) =
        g.toPseudoMetric.form (γ s) x y

/-- The actual maximal intervals form the open domain of the joint flow.
Uniqueness compares phase curves only on their defining intervals. -/
def MaximalGeodesicFlowType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoRiemannianMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita g.toPseudoMetric C →
    ∃ F : CurveFamily (Phase S),
      P202.GeodesicData.IsMaximalFamily S C F ∧
      IsOpen (flowDomain F) ∧
      (∀ z ∈ flowDomain F, FlowSmoothAt (phaseManifold S) F z ∧ PositionSmoothAt S F z) ∧
      ∀ (w : Phase S) (J : OpenTimeInterval) (r : ℝ → Phase S),
        P202.GeodesicData.IsMaximalThrough S C w J r →
        (F.interval w).carrier = J.carrier ∧ EqOn (F.curve w) r (F.interval w).carrier

def ConstantVelocityPairingType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoRiemannianMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita g.toPseudoMetric C →
    ∀ (I : OpenTimeInterval) (q : ℝ → Phase S),
      IsGeodesicOn S C I.carrier q →
      ∀ s ∈ I.carrier, ∀ t ∈ I.carrier,
        g.toPseudoMetric.form (q s).1 (q s).2 (q s).2 =
          g.toPseudoMetric.form (q t).1 (q t).2 (q t).2

/-- For a nonconstant geodesic it suffices for the signed velocity pairing
to be nonpositive once. Both causal time directions are preserved. -/
def TimeDirectionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} (o : TimeOrientation g) (C : Connection (tangentBundle S)),
    IsLeviCivita g.toPseudoMetric C →
    ∀ (I : OpenTimeInterval) (q : ℝ → Phase S),
      IsGeodesicOn S C I.carrier q →
      (¬ ∃ p : M, EqOn (fun t => (q t).1) (fun _ => p) I.carrier) →
      ∀ s ∈ I.carrier, g.toPseudoMetric.form (q s).1 (q s).2 (q s).2 ≤ 0 →
        ∀ t ∈ I.carrier,
          IsCausal g.toPseudoMetric (q t).2 ∧
          ((q t).2 ∈ o.futureCausal (q t).1 ↔ (q s).2 ∈ o.futureCausal (q s).1) ∧
          ((q t).2 ∈ @closure _ (fiberTopology S (q t).1) (o.past (q t).1) \ {0} ↔
           (q s).2 ∈ @closure _ (fiberTopology S (q s).1) (o.past (q s).1) \ {0})

end Specs.Geo0702.Causal.PseudoIVP
