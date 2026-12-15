import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLocalUpper

/-! Local metric balls in the proof of C04.05. -/

open scoped ENNReal

namespace Geo05.SmallBallsSpec

universe u

/-- On a quarter-radius ball, the intrinsic distance in any neighborhood containing
the full ball agrees with the ambient distance. -/
def intrinsicDist_eq_on_quarterBall : Prop :=
  ∀ {X : Type u} [MetricSpace X], Specs.Geo05.Intrinsic.lengthSpaceValue X →
    ∀ {x : X} {R : ℝ} {U : Set X}, 0 < R → Metric.ball x R ⊆ U →
      ∀ p q : U, (p : X) ∈ Metric.ball x (R / 4) →
        (q : X) ∈ Metric.ball x (R / 4) →
        Specs.Geo05.Intrinsic.intrinsicDistValue p q = edist (p : X) (q : X)

/-- Local intrinsic CAT(0) gives ambient convex CAT(0) balls at every sufficiently
small positive radius. -/
def hasConvexCATZeroBalls_of_locallyCATZero : Prop :=
  ∀ {X : Type u} [MetricSpace X], Specs.Geo05.Intrinsic.lengthSpaceValue X →
    LocalUpperSpec.locallyCATZero X → LocalUpperSpec.hasConvexCATZeroBalls X

/-- Ambient convex CAT(0) balls give local intrinsic CAT(0). -/
def locallyCATZero_of_hasConvexCATZeroBalls : Prop :=
  ∀ {X : Type u} [MetricSpace X],
    LocalUpperSpec.hasConvexCATZeroBalls X → LocalUpperSpec.locallyCATZero X

end Geo05.SmallBallsSpec
