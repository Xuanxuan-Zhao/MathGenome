import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.MvPolynomial.Eval

open scoped ContDiff

namespace Specs.JointGeometry

/-- Uniform polynomial approximation of a smooth ambient function and its coordinate
derivatives on a closed real box, including when the coordinate type is empty. -/
def approximateC1 : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ),
    ContDiff ℝ ∞ f → ∀ ε > (0 : ℝ),
      ∃ p : MvPolynomial (Fin n) ℝ, ∀ x ∈ Set.Icc a b,
        |MvPolynomial.eval x p - f x| < ε ∧
        ∀ i : Fin n,
          |fderiv ℝ (fun y => MvPolynomial.eval y p) x (Pi.single i 1) -
            fderiv ℝ f x (Pi.single i 1)| < ε

end Specs.JointGeometry
