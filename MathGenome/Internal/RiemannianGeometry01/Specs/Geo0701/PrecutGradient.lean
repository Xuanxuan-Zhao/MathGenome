import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PrecutInverse
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LocalScalarCalculus

set_option autoImplicit false

namespace Specs.Geo0701.PrecutGradient

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.ExponentialData P202.ExponentialJacobiData P202.CompleteExponentialData
open P202.CutTimeData (UnitDirection)
open Geo0701Specs.RadialData
open Specs.Geo0701.LocalScalar (gradientValue)
open Specs.Geo0701.LocalScalarCalculus (SmoothAt)
open scoped ENNReal

universe u

/-- The distance from the center is smooth on a neighborhood in the image
of a minimizing inverse branch. On the branch its gradient is the image
of the unit radial vector under the fiber differential of the exponential. -/
def precutGradientType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) {t : ℝ},
      0 < t → ENNReal.ofReal t < cutTime g F p v →
      let x := (F.curve ⟨p, v.val⟩ t).1
      let r := lengthDistance g p
      ∃ (h : OpenPartialHomeomorph (Phase S) (M × M)) (W : Set M),
        (⟨p, t • v.val⟩ : Phase S) ∈ h.source ∧ EndpointInverse.IsEndpointInverse S F h ∧
        IsOpen W ∧ x ∈ W ∧ (∀ z ∈ W, (p, z) ∈ h.target) ∧
        (∀ z ∈ W, SmoothAt (S := S) r z) ∧
        (∀ w : TangentSpace S p, (⟨p, w⟩ : Phase S) ∈ h.source →
          fiberExponential F p w ∈ W →
          0 < tangentNorm g p w ∧ r (fiberExponential F p w) = tangentNorm g p w ∧
          gradientValue g r (fiberExponential F p w) =
            fiberDifferential S F p w ((tangentNorm g p w)⁻¹ • w)) ∧
        gradientValue g r x = (F.curve ⟨p, v.val⟩ t).2

end Specs.Geo0701.PrecutGradient
