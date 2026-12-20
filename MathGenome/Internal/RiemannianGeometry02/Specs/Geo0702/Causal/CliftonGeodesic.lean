import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CliftonMetric
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.PseudoConnection

set_option autoImplicit false

namespace Specs.Geo0702.Causal.CliftonGeodesic

open _root_.SmoothManifolds (differential ModelChart)
open _root_.SmoothManifolds.TensorData
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.P202.ConnectionData _root_.P202.GeodesicData
open _root_.P202.MetricData (tangentStructure)
open _root_.Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.DilationQuotient
open Specs.Geo0702.Causal.CliftonMetric
open Set

/-- The explicit curve and its tangent projection are affine future null geodesics
for the two Levi–Civita connections. The hypotheses are supplied by metric descent. -/
def GeodesicsType : Prop :=
  ∀ (S : SmoothManifold 2 .euclidean PuncturedPlane)
    (T : SmoothManifold 2 .euclidean Torus)
    (e : ModelChart 2 .euclidean PuncturedPlane) (he : e ∈ S.smoothStructure.val)
    (hs : ∀ p : PuncturedPlane, p ∈ e.source)
    (heval : ∀ p : PuncturedPlane, (e p).val = p.val)
    (g : LorentzMetric S) (g' : LorentzMetric T)
    (o : TimeOrientation g) (o' : TimeOrientation g')
    (X : ∀ p, _root_.SmoothManifolds.TangentData.TangentSpace S p)
    (hp : IsLocalDiffeomorphism S T projectionValue),
    let coord := fun p => (tangentStructure S).fiberCoordinates.equiv e he p (hs p)
    (∀ p v w, g.toPseudoMetric.form p v w = planePairing p (coord p v) (coord p w)) →
    (∀ p, coord p (X p) = planeField p ∧ X p ∈ o.future p) →
    (∀ p v w, g'.toPseudoMetric.form (projectionValue p)
      (differential S T projectionValue hp.1 p v)
      (differential S T projectionValue hp.1 p w) = g.toPseudoMetric.form p v w) →
    (∀ p v, differential S T projectionValue hp.1 p v ∈ o'.futureCausal (projectionValue p) ↔
      v ∈ o.futureCausal p) →
    ∀ (C : Connection (tangentBundle S)) (C' : Connection (tangentBundle T)),
      IsLeviCivita g.toPseudoMetric C → IsLeviCivita g'.toPseudoMetric C' →
      ∃ q : ℝ → Phase S,
        (∀ t < 1, (q t).1.val 0 = 1 / (1 - t) ∧ (q t).1.val 1 = 0) ∧
        IsGeodesicOn S C (Iio 1) q ∧
        IsGeodesicOn T C' (Iio 1) (fun t =>
          ⟨projectionValue (q t).1, differential S T projectionValue hp.1 (q t).1 (q t).2⟩) ∧
        ∀ t < 1,
          IsNull g.toPseudoMetric (q t).2 ∧ (q t).2 ∈ o.futureCausal (q t).1 ∧
          IsNull g'.toPseudoMetric (differential S T projectionValue hp.1 (q t).1 (q t).2) ∧
          differential S T projectionValue hp.1 (q t).1 (q t).2 ∈
            o'.futureCausal (projectionValue (q t).1)

end Specs.Geo0702.Causal.CliftonGeodesic
