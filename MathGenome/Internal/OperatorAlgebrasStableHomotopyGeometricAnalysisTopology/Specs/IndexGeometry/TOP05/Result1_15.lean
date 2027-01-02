import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_12
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Hopf

noncomputable section
open JointGeometry.Spectra.Specs JointTopology.Homotopy.HHopf
namespace IndexGeometry.TOP05.HopfConeSpec
open HopfSpec UniversalSquaresSpec
open PowerLiftSpec (k)

def essential : ∀ {A X : BasedSpace.{0}}, BasedMap A X → ℕ → Prop
  | A, X, f, 0 => ¬ f.hom.HomotopicRel (BasedMap.const A X).hom {A.point}
  | _, _, f, r+1 => essential (suspMap f) r

def detection : Prop :=
  HopfSpec.cone ∧ ∀ p, Projection p → ∀ x : S,
    (∀ T : SteenrodSpec.Squares, ∃ a : Abs (mappingCone (eta p x)).space 2,
      Function.Bijective (fun c : k => c • a) ∧
      Function.Bijective (fun c : k => c • T.Sq _ 2 2 a) ∧ T.Sq _ 2 2 a ≠ 0) ∧
    ∀ r, essential (eta p x) r

end IndexGeometry.TOP05.HopfConeSpec
