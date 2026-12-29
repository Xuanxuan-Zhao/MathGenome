import MathGenome.Internal.PointSetTopology.Specs.D10Topology.Ch16.ConjugationNeeded
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best

namespace Specs.JointExpansions.AN13

open Specs.D10Topology.Ch16.ConjugationNeeded

/-- AN13, Proposition 3.4. On the compact circle the continuous map norm
is the uniform norm. The algebra is the range of evaluation at the coordinate. -/
def circlePolynomialConjugation : Prop :=
  (∀ c : ℂ, ContinuousMap.const Circle c ∈ polynomialAlgebra) ∧
  (∀ x y : Circle, x ≠ y → ∃ f ∈ polynomialAlgebra, f x ≠ f y) ∧
  Metric.infDist conjugateCoordinate (closure (polynomialAlgebra : Set C(Circle, ℂ))) = 1

end Specs.JointExpansions.AN13
