import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Residual
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Specs.JointGeometry.Savings

open scoped BigOperators
open Specs.JointGeometry.Residual (a)

/-- The first formula in (3). The sum index `j` represents source index `j + 1`. -/
def ExponentFormula : Prop :=
  ∀ (ks : ℕ → ℕ) (i : ℕ),
    a ks i ≤ ∑ j ∈ Finset.range i, ks (j + 1) * ((3 ^ (i - (j + 1)) + 1) / 2)

/-- The second formula in (3). The additive form of (1) expresses that each
degree subtraction is nonnegative. Only the steps through `i` are needed. -/
def DegreeFormula : Prop :=
  ∀ (ks m : ℕ → ℕ) (d i : ℕ),
    m 0 = 1 →
    (∀ j < i, m (j + 1) + ks (j + 1) = d * m j) →
    m i = d ^ i - ∑ j ∈ Finset.range i, ks (j + 1) * d ^ (i - (j + 1))

/-- The estimate valid at each residual step, including when its degree is zero. -/
def ExponentBudget : Prop :=
  ∀ (ks m : ℕ → ℕ) (d i : ℕ),
    3 ≤ d →
    m 0 = 1 →
    (∀ j < i, m (j + 1) + ks (j + 1) = d * m j) →
    a ks i + m i ≤ d ^ i

/-- The estimate from (3) and (4) with an earlier discard, outside case (5). -/
def LastStepBudget : Prop :=
  ∀ (ks m : ℕ → ℕ) (d n : ℕ),
    3 ≤ d →
    2 ≤ n →
    m 0 = 1 →
    (∀ j < n, m (j + 1) + ks (j + 1) = d * m j) →
    (∃ j, 1 ≤ j ∧ j < n ∧ 0 < ks j) →
    ¬ ((∀ j, 1 ≤ j → j < n - 1 → ks j = 0) ∧ ks (n - 1) = 1) →
    a ks n + m n + (d - 1) ≤ d ^ n

end Specs.JointGeometry.Savings
