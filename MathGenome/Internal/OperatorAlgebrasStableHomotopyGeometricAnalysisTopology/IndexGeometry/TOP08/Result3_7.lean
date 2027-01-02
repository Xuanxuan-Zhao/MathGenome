import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_7
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_A1

noncomputable section
namespace IndexGeometry.TOP08
open JointTopology JointTopology.Homotopy P202Specs.Topology

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- Keep the prescribed layers while transporting the lifted differential
from deck coordinates to the group of the marked incoming end. -/
theorem basedHandleIncidence : HandleGeometrySpec.basedIncidence := by
  intro B D x L N C T a b f left right
  have hC := TwoLevel.markedHCobordism D a b f left right
  obtain ⟨u, hu⟩ := D.property.1
  let U := u.trans f.toHomotopyEquiv
  let j := f ∘ D.val.incoming.incl
  have hj : U.toFun = j := funext fun z => congrArg f (hu z)
  let i : PointedMap B.M C.W.X x (j x) :=
    ⟨⟨j, hj ▸ U.toFun.continuous⟩, rfl⟩
  have iso : Function.Bijective i.induced :=
    (MatrixRealize.CellStep.ofEquiv U).congr (b := i.map) (congrFun hj) x
  letI := B.connected
  have conn := LayerRemoval.connected U
  obtain ⟨sc, reg, deck, action⟩ := Handles.covers C.W (j x)
  let labels := (MulEquiv.ofBijective i.induced iso).trans deck
  obtain ⟨A, hA⟩ := TwoLevel.basedMatrix T conn hC (j x) reg labels
    (Handles.incoming T reg).1
  exact ⟨i, deck, ⟨_, A⟩, rfl, iso, action, hA⟩

theorem cancelAfterHandleChanges : HandleGeometrySpec.cancelAfterChanges := by
  intro B D hd x X n initial moves
  exact TwoLevel.cancellation B D hd x n
    (TwoLevel.changes B D hd x X ⟨n, 1⟩ initial moves)

/-- TOP-08, Lemma 3.7. -/
theorem twoLevelHandleGeometry : HandleGeometrySpec.statement :=
  ⟨TwoLevel.ordered, markedLiftedAcyclic, basedHandleIncidence, TwoLevel.existence,
    TwoLevel.changes, cancelAfterHandleChanges, TwoLevel.realization⟩

end IndexGeometry.TOP08
