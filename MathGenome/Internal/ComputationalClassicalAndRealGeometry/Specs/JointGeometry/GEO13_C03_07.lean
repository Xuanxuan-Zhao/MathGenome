import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.Topology.Instances.Real.Lemmas

namespace Specs.JointGeometry.GEO13

open MvPolynomial
open scoped BigOperators

/-- Schmüdgen's theorem for a compact real basic closed set, including the
positive ball certificate in the generated preordering. -/
def schmudgen : Prop :=
  ∀ {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ),
    IsCompact (basicClosedSet g) →
      (∃ B : ℝ, 0 < B ∧ C B - (∑ j : Fin n, X j ^ 2) ∈ generatedPreordering g) ∧
      (∀ f : MvPolynomial (Fin n) ℝ,
        (∀ x ∈ basicClosedSet g, 0 < eval x f) → f ∈ generatedPreordering g)

end Specs.JointGeometry.GEO13
