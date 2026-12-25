import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C03_02

namespace Specs.JointGeometry.GEO13

open MvPolynomial

/-- The separating-state assertion of GEO13-C03-04. -/
def exists_separating_state : Prop :=
  ∀ {n : ℕ} (M : Set (MvPolynomial (Fin n) ℝ)), IsQuadraticModule M →
    ∀ {B : ℝ}, 0 < B → C B - (∑ j : Fin n, X j ^ 2) ∈ M →
    ∀ f : MvPolynomial (Fin n) ℝ, f ∉ M →
      ∃ L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ,
        L 1 = 1 ∧ (∀ m ∈ M, 0 ≤ L m) ∧ L f ≤ 0

end Specs.JointGeometry.GEO13
