import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.EndpointInverse
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialData

set_option autoImplicit false

namespace Specs.Geo0701.PrecutInverse

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.ExponentialData P202.CompleteExponentialData
open P202.CutTimeData (UnitDirection)
open Geo0701Specs.RadialData
open scoped ENNReal

universe u

/-- The fixed-base slice of a smooth endpoint inverse gives a local
diffeomorphism of the actual exponential at a strictly pre-cut vector.
The open slice over `W` consists of length-minimizing vectors. -/
def precutInverseType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) {t : ℝ},
      0 < t → ENNReal.ofReal t < cutTime g F p v →
      ∃ (h : OpenPartialHomeomorph (Phase S) (M × M)) (W : Set M),
        (⟨p, t • v.val⟩ : Phase S) ∈ h.source ∧
        EndpointInverse.IsEndpointInverse S F h ∧
        IsOpen W ∧ (F.curve ⟨p, v.val⟩ t).1 ∈ W ∧
        (∀ z ∈ W, (p, z) ∈ h.target) ∧
        ∀ z ∈ W, tangentNorm g (h.symm (p, z)).1 (h.symm (p, z)).2 =
          lengthDistance g p z

end Specs.Geo0701.PrecutInverse
