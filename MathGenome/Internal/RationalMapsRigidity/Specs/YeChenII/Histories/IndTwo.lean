import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTwoDefs

namespace YeChenII.IndTwoSpec

open DiskSpec (S UnitPhase A)
open RatdefsSpec (Rat)
open HiTwoDefsSpec
open D12Complex (SphereCoordinate sphereCoordinate)

/-- The separated radius is comparable to the maximum, the maximum cannot
drop by more than a fixed factor in one step, and a fixed closed disk in
maximum-radius coordinates stays separated and has comparable radius. -/
def ind_two_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S) (σ : ℝ),
    IsTwoLevelSystem f xStar H → IsTwoLevelSeparation f H σ →
    (∃ c : ℝ, 0 < c ∧ ∀ (z : S) (j : ℕ) (i : Fin 2),
      IsLevelSeparated f H σ i j z →
      c * maxLevelRadius f H j z ≤ twoLevelRadius f H i j z ∧
      twoLevelRadius f H i j z ≤ maxLevelRadius f H j z) ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (z : S) (j : ℕ),
      c₀ * maxLevelRadius f H j z ≤ maxLevelRadius f H (j + 1) z) ∧
    (∃ a l h : ℝ, 0 < a ∧ 0 < l ∧ 0 < h ∧
      ∀ (z : S) (j : ℕ) (i : Fin 2), IsLevelSeparated f H (2 * σ) i j z →
      ∀ (k : SphereCoordinate) (u : UnitPhase), z ∈ (sphereCoordinate k).source →
      ∀ w ∈ A k u z (maxLevelRadius f H j z) '' Metric.closedBall 0 (4 * a),
        w ∈ twoLevelDomain f H i j ∧
        l * maxLevelRadius f H j z ≤ twoLevelRadius f H i j w ∧
        twoLevelRadius f H i j w ≤ h * maxLevelRadius f H j z ∧
        IsLevelSeparated f H σ i j w)

end YeChenII.IndTwoSpec
