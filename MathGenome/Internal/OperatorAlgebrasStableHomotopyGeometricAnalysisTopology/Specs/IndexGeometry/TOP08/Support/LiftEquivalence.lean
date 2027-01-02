import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SimpleMaps

namespace IndexGeometry.TOP08.SimpleMaps
open P202.Cellular P202Specs.Topology JointTopology.Homotopy
universe u

def LiftEquivalence : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
    (f : ContinuousMap.HomotopyEquiv X Y) (_ : IsCellular f.toFun) (b : Y)
    {C D : Chains (Pi1 Y b)} (a : Map C D), lifted f.toFun b a → Equivalence a

end IndexGeometry.TOP08.SimpleMaps
