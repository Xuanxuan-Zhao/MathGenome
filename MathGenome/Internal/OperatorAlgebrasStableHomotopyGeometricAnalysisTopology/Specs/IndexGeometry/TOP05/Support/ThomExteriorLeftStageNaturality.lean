import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftRelativeTower

open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec

def coherent_stageSpec : Prop :=
  ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H],
    let G := connectedFamily B
    ∀ n : ℕ, ∃ x : Values M G n, Coherent M G x ∧ Lifts M F w G x

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
