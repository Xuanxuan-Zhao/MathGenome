import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomTransitionLoops

noncomputable section

open CategoryTheory HomotopicalAlgebra

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.JointRecord

open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy ConvolutionSpec
open OrthogonalComparison OrthogonalSpec DiagramTensor
open Cones (constant)

set_option backward.isDefEq.respectTransparency false

/-- A simultaneous factorization with a stagewise equal diagonal witness. -/
def Joint {X : W.Localization} {Y Z : SH} (a b : X ⟶ constant.obj Y) (v : Y ⟶ Z) : Prop :=
  ∃ (E : Sp.{0}) (p q : orthQ.obj E ⟶ Y) (l m : X ⟶ constant.obj (orthQ.obj E)),
    p ≫ v = q ≫ v ∧ l ≫ constant.map p = a ∧ l ≫ constant.map q = b ∧
    m ≫ constant.map p = m ≫ constant.map q ∧
    ∀ i, (evaluate i).map l = (evaluate i).map m

def finish_jointSpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) (P : Base B)
    [Preadditive H],
    let C := construction F M w
    let Y := Bounded.cylinderBase (F := F) P P P
    ∀ (k : Fast F C.exhaustion) (Z : H) (h : M.T Y ⟶ Z),
      (∀ i, M.arrow (inc C.exhaustion Y i) ≫ h = 0) →
      Joint (Bounded.left C P P P k ≫ Bounded.finish C k Y)
        (Bounded.right C P P P k ≫ Bounded.finish C k Y) (C.day.e.functor.map h)

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.JointRecord
