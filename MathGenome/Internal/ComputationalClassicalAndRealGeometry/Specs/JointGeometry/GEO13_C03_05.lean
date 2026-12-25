import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.Analysis.Real.Sqrt

namespace Specs.JointGeometry.GEO13

open MvPolynomial

/-- Every normalized positive state of a quadratic module with a ball
certificate is nonnegative on polynomials nonnegative on the enclosing box. -/
def state_nonneg_on_box : Prop :=
  ∀ {n : ℕ} (M : Set (MvPolynomial (Fin n) ℝ)), IsQuadraticModule M →
    ∀ {B : ℝ}, 0 < B → C B - (∑ j : Fin n, X j ^ 2) ∈ M →
    ∀ L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ, L 1 = 1 → (∀ p ∈ M, 0 ≤ L p) →
      ∀ a : MvPolynomial (Fin n) ℝ,
        (∀ x : Fin n → ℝ, (∀ j, x j ∈ Set.Icc (-Real.sqrt B) (Real.sqrt B)) →
          0 ≤ eval x a) →
        0 ≤ L a

end Specs.JointGeometry.GEO13
