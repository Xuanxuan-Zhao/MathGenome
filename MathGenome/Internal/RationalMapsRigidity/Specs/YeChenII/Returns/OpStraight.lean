import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRectangleDef

noncomputable section

namespace YeChenII.OpStraightSpec

open Set RtRectangleDefSpec DiskSpec

/-- Lemma 11.2, with uniform constants for a fixed compact interval of
half-side lengths. The placement carries the step vector with the rectangle. -/
def opStraight_type : Prop :=
  ∀ lower upper : ℝ, 0 < lower → lower ≤ upper →
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
      ∀ center phase X Y r d ε P,
        PlacedRectangleSmallStep center phase lower upper r₀ X Y r d ε P →
        ∃ Ψ : ℂ → ℂ,
          UnivalentOn (placedRectangle center phase X Y (4 * r)) Ψ ∧
          placedRectangle center phase X Y (5 * r) ⊆
            Ψ '' placedRectangle center phase X Y (4 * r) ∧
          MapsTo P (placedRectangle center phase X Y (5 * r))
            (placedRectangle center phase X Y (4 * r)) ∧
          (∀ z ∈ placedRectangle center phase X Y (5 * r),
            Ψ (P z) = Ψ z + rectangleStepVector phase d) ∧
          (∀ z ∈ placedRectangle center phase X Y (4 * r),
            ‖Ψ z - z‖ ≤ C * ε / r ^ 2 ∧ ‖deriv Ψ z - 1‖ ≤ C * ε / r ^ 3)

end YeChenII.OpStraightSpec
