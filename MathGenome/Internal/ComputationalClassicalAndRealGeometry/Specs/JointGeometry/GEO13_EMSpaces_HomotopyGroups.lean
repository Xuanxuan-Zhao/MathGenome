import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EMSpaces
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability

universe u

namespace JointGeometry.EMSpaces.Specs.Expected

/-- The positive cubical homotopy groups, connectedness, and the discrete
zeroth stage of the adopted mod-two representing family. -/
def stageHomotopyGroups : Prop :=
  ∀ n : ℕ, HasHomotopyGroups n (JointGeometry.EMSpaces.stageModel.{u} n)

end JointGeometry.EMSpaces.Specs.Expected
