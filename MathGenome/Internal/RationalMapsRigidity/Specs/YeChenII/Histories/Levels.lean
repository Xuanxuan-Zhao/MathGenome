import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTwoDefs

namespace YeChenII.LevelsSpec

open DiskSpec (S)
open RatdefsSpec (Rat)
open DynSpec (juliaSet)
open HiTwoDefsSpec (IsTwoLevelSystem maxLevelRadius IsTwoLevelSeparation)

/-- Two disjoint admissible complements can avoid the specified forward orbits. -/
def exists_twoLevelSystem_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ xStar : S,
    ∃ H : Fin 2 → Set S, IsTwoLevelSystem f xStar H

/-- The maximum of the two level radii is positive, decreasing with the level,
uniformly bounded, and uniformly vanishing on the Julia set. -/
def maxLevelRadius_properties_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S),
    IsTwoLevelSystem f xStar H →
    (∀ (z : S) (j : ℕ), 0 < maxLevelRadius f H j z) ∧
    (∀ z : S, Antitone (fun j => maxLevelRadius f H j z)) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ (z : S) (j : ℕ), maxLevelRadius f H j z ≤ B) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ j ≥ N, ∀ z ∈ juliaSet f, maxLevelRadius f H j z < ε)

/-- At each landing at least one complement stays a uniform distance away. -/
def exists_twoLevelSeparation_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S),
    IsTwoLevelSystem f xStar H → ∃ σ : ℝ, IsTwoLevelSeparation f H σ

end YeChenII.LevelsSpec
