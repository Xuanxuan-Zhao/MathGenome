import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftRealization

namespace IndexGeometry.TOP08.SimpleMaps
open P202.Cellular P202Specs.Topology JointTopology.Homotopy
universe u

def LiftHomotopySquare : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
    (f g : ContinuousMap.HomotopyEquiv X Y), IsCellular f.toFun → IsCellular g.toFun →
    f.toFun.Homotopic g.toFun → ∀ (b : Y) {C D U V : Chains (Pi1 Y b)}
    (a : Map C D) (d : Map U V), lifted f.toFun b a → lifted g.toFun b d →
    ∃ (r : Map C U) (s : Map D V), Transport.Monomial r ∧ Transport.Monomial s ∧
      Homotopic (comp s a) (comp d r)

end IndexGeometry.TOP08.SimpleMaps
