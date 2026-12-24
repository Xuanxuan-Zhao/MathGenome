import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnergyTest
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace YeChenII.HiEnergyBlocksSpec

open DiskSpec (S)
open EnergySpec (HasFiniteDirichletEnergy dirichletPairing)

noncomputable section

/-- The distinct gaps below the block length at which either same-family pairing
is positive. -/
def positiveEnergyGaps (a b q : ℤ) (hD hY : ℤ → S → ℝ) : Finset ℤ := by
  classical
  exact (Finset.Ioo 0 q).filter fun k =>
    ∃ i ∈ Finset.Icc a b, ∃ j ∈ Finset.Icc a b, j - i = k ∧
      (0 < dirichletPairing (hD i) (hD j) ∨ 0 < dirichletPairing (hY i) (hY j))

def historyEnergyBlocks_type : Prop :=
  ∀ (a b q : ℤ) (P : ℕ) (H : ℝ) (v : ℤ → ℝ) (hD hY : ℤ → S → ℝ),
    1 ≤ q →
    (∀ i ∈ Finset.Icc a b, 0 ≤ v i) →
    (∀ i ∈ Finset.Icc a b,
      HasFiniteDirichletEnergy (hD i) ∧ HasFiniteDirichletEnergy (hY i)) →
    (∀ i ∈ Finset.Icc a b,
      dirichletPairing (hD i) (hD i) ≤ H ∧ dirichletPairing (hY i) (hY i) ≤ H) →
    (positiveEnergyGaps a b q hD hY).card ≤ P →
    (∀ i ∈ Finset.Icc a b, ∀ j ∈ Finset.Icc a b, q ≤ j - i →
      dirichletPairing (hD i - hY i) (hD j - hY j) ≤ 0) →
    let w := ∑ i ∈ Finset.Icc a b, v i • (hD i - hY i)
    dirichletPairing w w ≤ 12 * H * (1 + 2 * (P : ℝ)) *
      ∑ i ∈ Finset.Icc a b, v i ^ 2

end

end YeChenII.HiEnergyBlocksSpec
