import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreEvaluation

namespace IndexGeometry.TOP08.FibreSphereDegreeSpec
open ThomFamily FibreEvaluationSpec
universe u

def degree : Prop :=
  ∀ n : ℕ,
  let a : C(TopCat.of (ULift.{u} ↥(P202.Cellular.Sphere (n+1))),pt.{u}) :=
    .const _ PUnit.unit
  ∀ s t : Square a a, push s.map (↑(n+1 : ℕ)) = push t.map (↑(n+1 : ℕ)) →
    Track (ptMap s.map) (ptMap t.map)

end IndexGeometry.TOP08.FibreSphereDegreeSpec
