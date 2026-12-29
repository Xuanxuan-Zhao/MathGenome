import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GGaugeBody
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEllipsoids
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_BM_DEF

open scoped Pointwise
open Metric Module JointAnalysis.AN08
universe u
namespace A056.Geometry.GBMSectionSpec

/-- The unit-ball identity supplied by gauge_norm_iff suffices for transport. -/
def bm_section : Prop :=
  ∀ {n : ℕ} (K : ConvexBody (E n))
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : X ≃ₗ[ℝ] E n), e '' closedBall 0 1 = (K : Set (E n)) →
    ∀ (V : Submodule ℝ X) [Nontrivial V] (D : ℝ),
    BM.distance ℝ V (E (finrank ℝ V)) ≤ D →
    let W := V.map e.toLinearMap
    let f := e.submoduleMap V
    finrank ℝ W = finrank ℝ V ∧
    ∃ (T : V ≃L[ℝ] E (finrank ℝ V)) (Q : Set W),
      ‖T.toContinuousLinearMap‖ = 1 ∧ ‖T.symm.toContinuousLinearMap‖ ≤ D ∧
      Q = (fun y => f (D⁻¹ • T.symm y)) '' closedBall 0 1 ∧
      IsCenteredEllipsoid Q ∧
      Q ⊆ Subtype.val ⁻¹' (K : Set (E n)) ∧
      Subtype.val ⁻¹' (K : Set (E n)) ⊆ D • Q

end A056.Geometry.GBMSectionSpec
