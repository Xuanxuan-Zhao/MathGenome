import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.GrowingTests
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Interval.Finset.Nat

open scoped Classical

namespace ShiftLimits.HammingMeanSpec

open GrowingTestsSpec

/-- Each ball occupies the stated fraction of the binary cube. -/
def ballFractionStatement : Prop :=
  ∀ {k a : ℕ}, a ≤ k → ∀ w : Fin k → ZMod 2,
    ((Finset.univ.filter (· ∈ binaryHammingBall w a)).card : ℝ) /
      (Fintype.card (Fin k → ZMod 2) : ℝ) = binaryHammingBallFraction k a

/-- The uniform expectation over one common centre is the finite arithmetic mean
of the number of hits among starts from `1` through `N`. -/
def meanStatement : Prop :=
  ∀ {k m a N : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2)),
    A.rank = k → a ≤ k →
    (↑(∑ w : Fin k → ZMod 2,
      ((Finset.Icc 1 N).filter
        (fun n => A.mulVec (liouvilleBitWord m n) ∈ binaryHammingBall w a)).card) : ℝ) /
      (Fintype.card (Fin k → ZMod 2) : ℝ) =
        (N : ℝ) * binaryHammingBallFraction k a

end ShiftLimits.HammingMeanSpec
