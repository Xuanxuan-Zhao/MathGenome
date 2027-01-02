import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocStages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocGlue

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent
open BottSpaceSpec ThomFunctorSpec Block Filtration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def compatiblePathsSpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) (P Q U : Base B),
    letI := (construction F M w).day.mc
    let X := towerModel F M w P Q U
    let b := fun i => (Reedy.project X.diagram).app i ≫ X.cone.ι.app i
    ∃ (s : StageData F M w P Q U) (h : ∀ i, s.paths i),
      Glue.Compatible (R := Reedy.replace.obj X.diagram) s.J b s.f s.g h

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent
