import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.Analysis.Real.Sqrt

namespace Specs.JointGeometry.GEO13

open scoped BigOperators

/-- A polynomial square penalty with a uniform positive margin on the box
used in the proof of Putinar's theorem. -/
def exists_polynomial_penalty : Prop :=
  ∀ {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ) (f : MvPolynomial (Fin n) ℝ)
    (B : ℝ), 0 < B →
    let D : Set (Fin n → ℝ) :=
      Set.pi Set.univ (fun _ => Set.Icc (-Real.sqrt B) (Real.sqrt B))
    basicClosedSet g ⊆ D →
    (∀ x ∈ basicClosedSet g, 0 < MvPolynomial.eval x f) →
    ∃ ε c : ℝ, 0 < ε ∧ 0 ≤ c ∧
      ∃ b : Fin k → MvPolynomial (Fin n) ℝ, ∀ x ∈ D,
        ε ≤ MvPolynomial.eval x f -
          c * ∑ i, (MvPolynomial.eval x (b i)) ^ 2 * MvPolynomial.eval x (g i)

end Specs.JointGeometry.GEO13
