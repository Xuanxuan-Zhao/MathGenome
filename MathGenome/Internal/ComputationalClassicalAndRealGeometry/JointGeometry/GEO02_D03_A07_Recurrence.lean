import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Recurrence

open scoped BigOperators

namespace JointGeometry

/-- The homogeneous Gröbner degree bound with `A₋₁(e)` at position zero. -/
def homogeneousDegreeBound : ℕ → ℕ → ℕ :=
  Specs.JointGeometry.homogeneousDegreeBound

@[simp] theorem homogeneousDegreeBound_negOne (e : ℕ) :
    homogeneousDegreeBound e 0 = 2 * e := by
  simp only [homogeneousDegreeBound, Specs.JointGeometry.homogeneousDegreeBound.eq_1]

@[simp] theorem homogeneousDegreeBound_zero (e : ℕ) :
    homogeneousDegreeBound e 1 = e ^ 2 + 2 * e := by
  simp only [homogeneousDegreeBound, Specs.JointGeometry.homogeneousDegreeBound.eq_2]

theorem homogeneousDegreeBound_step (e r : ℕ) (hr : 1 ≤ r) :
    homogeneousDegreeBound e (r + 1) =
      2 + (homogeneousDegreeBound e r).choose 2 +
        ∑ ell ∈ Finset.Icc 3 (r + 1),
          (homogeneousDegreeBound e (r + 1 - ell)).choose (ell + 1) := by
  cases r with
  | zero => omega
  | succ n =>
      unfold homogeneousDegreeBound
      conv_lhs => rw [Specs.JointGeometry.homogeneousDegreeBound.eq_3]
      exact congrArg (fun tail => 2 + (Specs.JointGeometry.homogeneousDegreeBound e
        (n + 1)).choose 2 + tail)
        (Finset.sum_attach (Finset.Icc 3 (n + 2)) (fun ell =>
          (Specs.JointGeometry.homogeneousDegreeBound e (n + 2 - ell)).choose (ell + 1)))

end JointGeometry
