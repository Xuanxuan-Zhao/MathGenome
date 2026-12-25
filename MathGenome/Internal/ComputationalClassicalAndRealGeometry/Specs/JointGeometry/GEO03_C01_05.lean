import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_DirectedSides
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace JointGeometry.Specs.GEO03

set_option linter.checkUnivs false

/-- Menelaus's criterion with the cyclic directed ratios on BC, CA, and AB.
The side points may divide their side lines internally or externally. -/
def DirectedMenelaus : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {A B C D E F : P} (h : IsDirectedTriangle A B C D E F),
    Collinear ℝ ({D, E, F} : Set P) ↔
      directedRatio h.2.1 * directedRatio h.2.2.1 * directedRatio h.2.2.2 = -1

end JointGeometry.Specs.GEO03
