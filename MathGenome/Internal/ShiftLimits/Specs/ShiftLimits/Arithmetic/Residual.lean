import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PowerData
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter
open scoped Topology

namespace ShiftLimits.ResidualSpec

/-- The limiting prime discrepancies form a convergent series of total mass at most (C). -/
def persistentPrimeDistance : Prop :=
  ∀ {f : Phase} {N : ℕ → ℕ+}, Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∀ d : PowerDataSpec.PositivePowerData f N,
      let term := fun p : {p : ℕ // p.Prime} =>
        ‖(1 : ℂ) - (d.persistent p.val : ℂ)‖ ^ 2 / (p.val : ℝ)
      Summable term ∧ ∑' p, term p ≤ d.approximation.bound

/-- At every fixed prime the moving residual tends to one. -/
def residualPrimeConvergence : Prop :=
  ∀ {f : Phase} {N : ℕ → ℕ+} (d : PowerDataSpec.PositivePowerData f N),
    Phase.PrimeConvergence (PowerDataSpec.powerResidual d)

/-- The square-root prime distance is bounded at each selected cutoff. -/
def residualSqrtDistance : Prop :=
  ∀ {f : Phase} {N : ℕ → ℕ+}, Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∀ (d : PowerDataSpec.PositivePowerData f N) (j : ℕ),
      √(Phase.delta (N (d.approximation.subsequence j) : ℕ)
          (PowerDataSpec.powerResidual d j) 1) ≤ 2 * √d.approximation.bound

/-- The positive-power residual at the selected cutoffs satisfies both prime conditions. -/
def residualRowConditions : Prop :=
  ∀ {f : Phase} {N : ℕ → ℕ+}, Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∀ d : PowerDataSpec.PositivePowerData f N,
      Phase.RowConditions (fun j => (N (d.approximation.subsequence j) : ℕ))
        (PowerDataSpec.powerResidual d)

end ShiftLimits.ResidualSpec
