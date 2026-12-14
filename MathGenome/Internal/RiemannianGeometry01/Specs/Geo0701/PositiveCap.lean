import MathGenome.Internal.LinearPDE.P201Specs.Common.SpatialInterfaces

open MeasureTheory Set Metric TopologicalSpace
open scoped ContDiff

namespace Geo0701.PositiveCapSpecs

open P201Specs

/-- Smooth data on a neighborhood of the closed ball, ordered by the given data,
with an open-ball Sobolev class outside the zero-boundary submodule. -/
def existsPositiveCapStatement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (z y : Space n) (r : ℝ), 0 < r → dist y z = r →
    ∀ (u : Space n → ℝ),
      ContinuousOn u (closedBall z r) →
      (∀ x ∈ closedBall z r, 0 ≤ u x) → 0 < u y →
      ∃ (w : Space n → ℝ) (U : Set (Space n)), IsOpen U ∧ closedBall z r ⊆ U ∧
        ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ closedBall z r, 0 ≤ w x ∧ w x ≤ u x) ∧
        let B : Domain n := ⟨ball z r, isOpen_ball⟩
        ∃ v : H ℝ B 1, (hUnderlying B 1 v : Space n → ℝ) =ᵐ[domainMeasure B] w ∧
          v ∉ hZeroSubmodule ℝ B

end Geo0701.PositiveCapSpecs
