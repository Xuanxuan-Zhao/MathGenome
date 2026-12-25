import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Separation
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Specs.JointGeometry.GEO13

open scoped BigOperators InnerProductSpace
open MvPolynomial

/-- Separation under the ball condition, and the Hilbert space representation
of every normalized positive state under the same condition. The algebra map
is polynomial evaluation, specified by its values on the coordinates. -/
def separating_states_and_coordinate_operators : Prop :=
  exists_separating_state ∧
    ∀ {n : ℕ} (M : Set (MvPolynomial (Fin n) ℝ)), IsQuadraticModule M →
      ∀ {B : ℝ}, 0 < B → C B - (∑ j : Fin n, X j ^ 2) ∈ M →
      ∀ L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ, L 1 = 1 → (∀ a ∈ M, 0 ≤ L a) →
        ∃ (H : Type) (normed : NormedAddCommGroup H),
          letI := normed
          ∃ (innerSpace : InnerProductSpace ℝ H),
            letI := innerSpace
            ∃ (_ : CompleteSpace H) (T : Fin n → H →L[ℝ] H) (e : H)
              (evalOp : MvPolynomial (Fin n) ℝ →ₐ[ℝ] (H →L[ℝ] H)),
              (∀ j, evalOp (X j) = T j) ∧
              (∀ i j, Commute (T i) (T j)) ∧
              (∀ j, IsSelfAdjoint (T j) ∧ ‖T j‖ ≤ Real.sqrt B) ∧
              ‖e‖ = 1 ∧
              ∀ a, L a = ⟪evalOp a e, e⟫_ℝ

end Specs.JointGeometry.GEO13
