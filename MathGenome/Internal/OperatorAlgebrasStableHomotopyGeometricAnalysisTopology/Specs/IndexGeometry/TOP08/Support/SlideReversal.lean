import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatrixDualIncidence
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DetOrientation

namespace IndexGeometry.TOP08.SlideReversalSpec
open Geometry BandSpec MatrixDualSpec JointTopology
open JointTopology.HandleData JointTopology.SurgeryData
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.Topology

/-- Orientability on the original middle smooth atlas. -/
def statement : Prop :=
  ∀ {d k l n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (T : TwoLayer C k) (_hd : 5 ≤ d), 2 ≤ k → 2 ≤ l → k+l = d → (k = 2 ∨ l = 2) →
    Nonempty (DetData.SmoothOrientation T.middle.smooth) →
    ∀ {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
      {p : E → C.W.X}, regularCover p →
    ∀ A : Matrix (Fin n) (Fin n) (RingOf (deckGroup p)), incidenceAt T p A →
      ∃ U : TwoLayer (DualData.turn C) l,
        incidenceAt U p (Matrix.of fun i j => (1 : ℤˣ).val • bar (A j i))

end IndexGeometry.TOP08.SlideReversalSpec
