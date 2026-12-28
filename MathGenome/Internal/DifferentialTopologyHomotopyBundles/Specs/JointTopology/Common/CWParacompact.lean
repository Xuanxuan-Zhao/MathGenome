import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CW
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.UnitInterval

open P202.Cellular
universe u
namespace JointTopology.CWParacompactSpec

def base : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X], ParacompactSpace X

def cylinder : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X], ParacompactSpace (X × unitInterval)

end JointTopology.CWParacompactSpec
