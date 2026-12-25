import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat

open scoped BigOperators

namespace Specs.JointGeometry

def homogeneousDegreeBoundType : Type := ℕ → ℕ → ℕ

/-- The first argument is the generator degree (e). Position (n) stores (A_{n-1}(e)). -/
def homogeneousDegreeBound : homogeneousDegreeBoundType
  | e, 0 => 2 * e
  | e, 1 => e ^ 2 + 2 * e
  | e, n + 2 =>
      2 + (homogeneousDegreeBound e (n + 1)).choose 2 +
        ∑ ell ∈ (Finset.Icc 3 (n + 2)).attach,
          (homogeneousDegreeBound e (n + 2 - ell.val)).choose (ell.val + 1)
termination_by _ n => n
decreasing_by
  · omega
  · have hlo := (Finset.mem_Icc.mp ell.property).1
    omega

def HomogeneousDegreeBoundNegOne : Prop :=
  ∀ e : ℕ, homogeneousDegreeBound e 0 = 2 * e

def HomogeneousDegreeBoundZero : Prop :=
  ∀ e : ℕ, homogeneousDegreeBound e 1 = e ^ 2 + 2 * e

def HomogeneousDegreeBoundStep : Prop :=
  ∀ e r : ℕ, 1 ≤ r →
    homogeneousDegreeBound e (r + 1) =
      2 + (homogeneousDegreeBound e r).choose 2 +
        ∑ ell ∈ Finset.Icc 3 (r + 1),
          (homogeneousDegreeBound e (r + 1 - ell)).choose (ell + 1)

end Specs.JointGeometry
