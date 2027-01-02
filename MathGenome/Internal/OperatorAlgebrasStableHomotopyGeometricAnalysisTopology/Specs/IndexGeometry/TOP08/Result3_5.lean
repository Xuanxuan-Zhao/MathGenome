import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HCobordism
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_8

noncomputable section
namespace IndexGeometry.TOP08.MarkedSpec
open Geometry P202Specs.Topology JointTopology.Homotopy

abbrev TorsionType := ∀ {B : IncomingManifold}, HCobordism B →
  (b : B.M) → Wh (Pi1 B.M b) → Prop

/-- Pull the universal cover of the marked base back along an inverse
to the incoming inclusion. Compute relative to the whole incoming face. -/
def torsion : TorsionType := fun {B} C b t =>
  ∃ (e : ContinuousMap.HomotopyEquiv B.M C.val.W),
    (∀ x, e.toFun x = C.val.incoming.incl x) ∧
    ∃ P : SimpleSpec.SmoothPair C.val.W (Set.range C.val.incoming.incl),
      letI := P.cw
      SimpleSpec.relative P.sub e.invFun b t

abbrev SType := ∀ {B : IncomingManifold}, MarkedCobordism B → Prop

def isS : SType := fun {B} C =>
  ∃ h : IsHCobordism C, ∃ b : B.M, torsion ⟨C,h⟩ b 0

def acyclic : Prop :=
  ∀ {B : IncomingManifold} (C : HCobordism B)
    {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] (p : E → C.val.W),
    Covering p → ∀ n : ℤ, Subsingleton (TOP05.Chains.relativeHomology
      ⟨TopCat.of E, p ⁻¹' Set.range C.val.incoming.incl⟩ ℤ n)

end IndexGeometry.TOP08.MarkedSpec
