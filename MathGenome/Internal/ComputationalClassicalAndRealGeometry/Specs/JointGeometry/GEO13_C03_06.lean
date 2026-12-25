import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.Basic.Real.Basic

namespace Specs.JointGeometry.GEO13

open MvPolynomial
open scoped BigOperators

/-- Putinar's theorem under the ball certificate. Membership in the generated
quadratic module gives a free sum of squares and one sum-of-squares multiplier
for each generator. -/
def putinar : Prop :=
  ∀ {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ) (f : MvPolynomial (Fin n) ℝ),
    (∃ B : ℝ, 0 < B ∧ C B - (∑ j : Fin n, X j ^ 2) ∈ generatedQuadraticModule g) →
    (∀ x ∈ basicClosedSet g, 0 < eval x f) →
    f ∈ generatedQuadraticModule g

end Specs.JointGeometry.GEO13
