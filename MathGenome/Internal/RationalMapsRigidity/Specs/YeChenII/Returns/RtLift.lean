import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylData

noncomputable section

open Set Metric

namespace YeChenII.RtLiftSpec

open RtCylDataSpec
open DiskSpec (HolomorphicOn sphereFinite)

/-- Construct the long-return displacement on the union of the radius-seven
windows, then extend it by period one to the straight strip. -/
def cylinder_lift_type : Prop :=
  ∀ (r : CylinderReturn) (C : CylinderData) (ε : ℝ),
    0 ≤ ε → ε ≤ 1 / 4 → 0 < C.τ → C.τ < 1 / 100 →
    CylinderGraph r C → FixedCylinderWindows r C ε →
    (∀ y ∈ C.heights.withEnds, CylinderStopLongReturnBound r C.τ (C.center y)) →
    ∃ (δ Δ : ℂ → ℂ),
      (∀ y ∈ C.heights.withEnds,
        HolomorphicOn (ball (C.graph y) 7) δ ∧
        (∀ z ∈ ball (C.graph y) 7,
          (∃! v : ℂ, ‖v - z‖ ≤ 2 * C.τ ∧
            r.iterate r.h (C.W z) = sphereFinite (C.W v)) ∧
          ‖δ z‖ < 2 * C.τ ∧
          r.iterate r.h (C.W z) = sphereFinite (C.W (z + δ z)) ∧
          deriv C.W (z + δ z) ≠ 0) ∧
        (∀ z ∈ ball (C.graph y) 7, z + 1 ∈ ball (C.graph y) 7 →
          δ (z + 1) = δ z) ∧
        EqOn Δ δ (ball (C.graph y) 5 ∩ C.heights.strip 4)) ∧
      CylinderLiftOnStrip {C with Δ := Δ} ∧
      CylinderLiftDerivativeBound {C with Δ := Δ} 2 ∧
      CylinderLiftEquations r {C with Δ := Δ}

end YeChenII.RtLiftSpec
