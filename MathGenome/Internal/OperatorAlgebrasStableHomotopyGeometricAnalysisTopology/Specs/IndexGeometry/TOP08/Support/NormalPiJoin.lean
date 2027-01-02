import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.NormalPiHandle
noncomputable section
namespace IndexGeometry.TOP08.NormalPiJoinSpec
open NormalSpec NormalMapSpec PDSpec Surgery Surgery.Normal
open NormalPiSpec P202.Cellular

def joinType : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [ConnectedSpace X] (A : Subcomplex X)
    {n : ℕ} {z : H (X := X) A.carrier n}, 5 ≤ n → finitePair.{0,0} A n z →
    ∀ (R : PairMap A.carrier n z) (x : X),
    ∃ B : Based z R.ξ x,
      Relation.ReflTransGen (fun L K => Nonempty (Move 0 L K))
        (⟨R.rep,R.degree⟩ : Level z R.ξ) B.L

end IndexGeometry.TOP08.NormalPiJoinSpec
