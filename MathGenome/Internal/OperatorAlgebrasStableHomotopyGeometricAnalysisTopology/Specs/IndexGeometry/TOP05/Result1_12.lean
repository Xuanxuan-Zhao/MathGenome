import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalSquares

noncomputable section
open JointGeometry.HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open JointGeometry.Squares.Specs JointGeometry.Cartan.Specs
open P202Specs.CupProduct (NaturalCohomologyRing)
open P202Specs.RealProjectiveRing (cupPower)

namespace IndexGeometry.TOP05.SteenrodSpec
open PowerLiftSpec (k)
open RealProjectiveSpec (RP projection Detects)
open UniversalSquaresSpec
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-- A single choice of squares and of the universal classes computing them.
The three families consist of linear maps in every nonnegative degree.
Laws includes naturality, identity, top square and instability. -/
structure Squares where
  ι : Family
  D : ∀ i, Operation.{0} i
  Sq : AbsoluteFamily.{0}
  relative : RelativeFamily.{0}
  reduced : ReducedFamily.{0}
  M : Change
  μ : NaturalCohomologyRing.{0,0} k
  u : Abs RP 1
  normalized : EMRepresentSpec.Normalized ι
  represents : EMRepresentSpec.Represents ι
  coherent : Coherent D
  aw : IsAlexanderWhitney (D 0)
  laws : Laws D Sq relative reduced
  external : External Sq
  internal : Internal Sq
  suspension : Suspension reduced
  connecting : Connecting Sq relative
  consistent : CupSquaresSpec.Consistent Sq relative reduced
  cups : ScalarSpec.Cups k M
  crosses : ScalarSpec.Crosses k M
  cone : CupSquaresSpec.ConeComparison M reduced
  generator : Detects projection u
  powers : ∀ j, Function.Bijective (fun r : k => r • cupPower (μ.ring RP) u j)
  expansion : Comparison ι M Sq μ u
  degreeZero : ∀ X, Sq X 0 0 = LinearMap.id ∧ ∀ j, 0 < j → Sq X 0 j = 0

/-- Apply the right factor first, with output in degree n + (a + b). -/
def Squares.compose (S : Squares) (X : TopCat.{0}) (n a b : ℕ) (x : Abs X n) :
    Abs X (n+(a+b)) :=
  regrade (fun j => JointGeometry.Homology.Specs.HC k X j)
    (show (n+b)+a = n+(a+b) by omega) (S.Sq X (n+b) a (S.Sq X n b x))

def construction : Prop :=
  Nonempty Squares ∧ models ∧ lifts ∧ diagonals ∧ based

end IndexGeometry.TOP05.SteenrodSpec
