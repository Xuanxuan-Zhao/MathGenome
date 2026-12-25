import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Recurrence
import Mathlib.Basic.Real.Basic

open scoped BigOperators

namespace Specs.JointGeometry

/-- Position `r` stores `A_{r-1}`. Cubing that value and squaring the next
expresses growth by the power `3/2` for nonnegative values. The case `r = 0`
is the initial growth from `A₋₁` to `A₀`. -/
def HomogeneousDegreeBoundGrowth : Prop :=
  ∀ e : ℕ, 2 ≤ e → ∀ r : ℕ,
    homogeneousDegreeBound e r ^ 3 ≤ homogeneousDegreeBound e (r + 1) ^ 2

/-- The finite sum in the recurrence for `A_r` has the stated bound with
constant `5/96`, with the denominator cleared. -/
def HomogeneousDegreeBoundTailEstimate : Prop :=
  ∀ e : ℕ, 2 ≤ e → ∀ r : ℕ, 1 ≤ r →
    96 * (∑ ell ∈ Finset.Icc 3 (r + 1),
      (homogeneousDegreeBound e (r + 1 - ell)).choose (ell + 1)) ≤
      5 * homogeneousDegreeBound e r ^ 2

def HomogeneousDegreeBoundSquare : Prop :=
  ∀ e : ℕ, 2 ≤ e → ∀ r : ℕ, 1 ≤ r →
    homogeneousDegreeBound e (r + 1) ≤ homogeneousDegreeBound e r ^ 2

/-- The closed-form bound for `A_r` for every nonnegative index `r`. -/
def HomogeneousDegreeBoundEstimate : Prop :=
  ∀ e : ℕ, 2 ≤ e → ∀ r : ℕ,
    (homogeneousDegreeBound e (r + 1) : ℝ) ≤
      2 * ((e : ℝ) ^ 2 / 2 + e) ^ (2 ^ (r + 1) : ℕ)

end Specs.JointGeometry
