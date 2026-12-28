import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCollar

namespace JointTopology.C3_1
open HandleData GlueData
universe u

def gluingType : Prop := topologyType.{u} ∧ glueType.{u} ∧ zeroType.{u}

def equivalenceType : Prop := ∀ n : ℕ,
  Equivalence (@cobordant.{u} n) ∧ Equivalence (@orientedCobordant.{u} n)

end JointTopology.C3_1
