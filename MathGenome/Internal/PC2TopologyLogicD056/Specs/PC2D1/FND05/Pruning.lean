import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Weihrauch
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CompactExamples

namespace PC2D1.FND05.Pruning
open Weihrauch MetricNames CompactExamples BinaryTrees
noncomputable section
attribute [local instance] PiNat.metricSpace

def treeName (T : BitTree) : Name := fun i => (characteristic T i).toNat

/-- A path is returned in the same Cantor presentation as for closed choice. -/
def pathChoice : Problem :=
  represented (fun p T => p = treeName T) (Valid point) IsInfinite IsPath

def equivalenceSpec : Prop := Equivalent (closedChoice point) pathChoice

end
end PC2D1.FND05.Pruning
