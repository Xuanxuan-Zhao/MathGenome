import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk

noncomputable section

namespace YeChenII.RtRectangleDefSpec

abbrev rectangleHalfSideBounds_type := ℝ → ℝ → ℝ → ℝ → Prop

/-- Both half-sides lie in the same fixed compact interval of positive reals. -/
def rectangleHalfSideBounds : rectangleHalfSideBounds_type :=
  fun lower upper X Y =>
    0 < lower ∧ lower ≤ X ∧ X ≤ upper ∧ lower ≤ Y ∧ Y ≤ upper

abbrev trimmedRectangle_type := ℝ → ℝ → ℝ → Set ℂ

/-- The open rectangle (R_s) in horizontal coordinates. Negative (s) enlarges it. -/
def trimmedRectangle : trimmedRectangle_type :=
  fun X Y s => {z | |z.re| < X - s ∧ |z.im| < Y - s}

abbrev placedRectangle_type := ℂ → DiskSpec.UnitPhase → ℝ → ℝ → ℝ → Set ℂ

/-- Apply the rotation and then translate the rectangle to the given center. -/
def placedRectangle : placedRectangle_type :=
  fun center phase X Y s =>
    (fun z : ℂ => center + (phase : ℂ) * z) '' trimmedRectangle X Y s

abbrev rectangleStepVector_type := DiskSpec.UnitPhase → ℝ → ℂ

/-- The horizontal real step in the rotated coordinates. -/
def rectangleStepVector : rectangleStepVector_type :=
  fun phase d => (phase : ℂ) * (d : ℂ)

abbrev rectangleSmallStepBounds_type := ℝ → ℝ → ℝ → ℝ → Prop

/-- The bound (r₀) can be chosen uniformly over the interval of half-sides. -/
def rectangleSmallStepBounds : rectangleSmallStepBounds_type :=
  fun r₀ r d ε => 0 < r ∧ r < r₀ ∧ 0 < |d| ∧ |d| ≤ r ^ 2 ∧ 0 ≤ ε ∧ ε ≤ r ^ 5

abbrev RectangleSmallStep_type :=
  ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop

/-- The input hypotheses of Lemma 11.2 in horizontal coordinates. -/
def RectangleSmallStep : RectangleSmallStep_type :=
  fun lower upper r₀ X Y r d ε P =>
    rectangleHalfSideBounds lower upper X Y ∧
    rectangleSmallStepBounds r₀ r d ε ∧
    DiskSpec.HolomorphicOn (trimmedRectangle X Y 0) P ∧
    ∀ z ∈ trimmedRectangle X Y 0, ‖P z - z - (d : ℂ)‖ ≤ ε * |d|

abbrev PlacedRectangleSmallStep_type :=
  ℂ → DiskSpec.UnitPhase → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop

/-- The small-step hypotheses on a translated and rotated rectangle. -/
def PlacedRectangleSmallStep : PlacedRectangleSmallStep_type :=
  fun center phase lower upper r₀ X Y r d ε P =>
    rectangleHalfSideBounds lower upper X Y ∧
    rectangleSmallStepBounds r₀ r d ε ∧
    DiskSpec.HolomorphicOn (placedRectangle center phase X Y 0) P ∧
    ∀ z ∈ placedRectangle center phase X Y 0,
      ‖P z - z - rectangleStepVector phase d‖ ≤ ε * |d|

end YeChenII.RtRectangleDefSpec
