import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Intrinsic

/-! The closed-ball estimate used in the metric Hopf–Rinow proof. -/

namespace Specs.Geo05.BallReach

universe u

/-- A point within distance `R` of `o` can be reached from the closed
`r`-ball about `o` with an error of at most `R + η - r`. -/
def Reach : Prop :=
  ∀ {X : Type u} [MetricSpace X], Intrinsic.lengthSpaceValue X →
    ∀ {o x : X} {r R η : ℝ}, 0 ≤ r → r ≤ R → dist o x ≤ R → 0 < η →
      ∃ z : X, dist o z ≤ r ∧ dist z x ≤ R + η - r

end Specs.Geo05.BallReach
