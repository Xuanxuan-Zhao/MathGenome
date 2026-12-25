import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import Mathlib.Topology.Instances.Real.Lemmas

namespace Specs.JointGeometry.GEO13_BasicOpen

open _root_.JointGeometry.OrderedRing

/-- Every open semialgebraic subset of real coordinate space is a finite union
of finite intersections of strict polynomial positivity sets. -/
def BasicOpen : Prop :=
  ∀ {n : ℕ} (U : Set (Fin n → ℝ)), IsOpen U → IsSemialgebraic U →
    ∃ (r : ℕ) (k : Fin r → ℕ)
      (p : ∀ i : Fin r, Fin (k i) → MvPolynomial (Fin n) ℝ),
      ∀ x, x ∈ U ↔ ∃ i : Fin r, ∀ j : Fin (k i), 0 < MvPolynomial.eval x (p i j)

end Specs.JointGeometry.GEO13_BasicOpen
