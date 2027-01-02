import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.NormalPi
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KernelGenerators

noncomputable section
namespace IndexGeometry.TOP08.BelowMiddleSpec
open NormalMapSpec PDSpec P202.Cellular P202.Topology.MappingCylinder
open JointTopology.Homotopy.HRel.Spec

/-- On total spaces. The stationary side fixes the full boundary germ,
including all marked faces of a bordism with rounded corners. -/
def conclusion {X : TopCat.{0}} {Y : Set X} {n : ℕ} {z : H Y n}
    (R : PairMap Y n z) : Prop :=
  ∃ L : NormalPiSpec.Level z R.ξ,
    Nonempty (Gluing (stationaryModels n R.ξ).piece R.rep L.R) ∧
    relativeConnected (n / 2) (Set.range (bottom L.R.f))

def closed : Prop :=
  ∀ (X : TopCat.{0}) [CWStructure X] [ConnectedSpace X]
    {n : ℕ} {z : Absolute X n}, 5 ≤ n → finiteComplex.{0,0} X n z →
    ∀ R : ClosedMap X n z, conclusion R

def relative : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [ConnectedSpace X] (A : Subcomplex X)
    {n : ℕ} {z : H (X := X) A.carrier n}, 5 ≤ n → finitePair.{0,0} A n z →
    ∀ R : PairMap A.carrier n z, conclusion R

end IndexGeometry.TOP08.BelowMiddleSpec
