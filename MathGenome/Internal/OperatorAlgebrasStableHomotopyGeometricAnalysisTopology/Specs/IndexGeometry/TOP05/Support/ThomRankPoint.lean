import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorStages

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Augmentation
open BottSpaceSpec ThomLevels ThomFunctorSpec

def ExtendsAtPoint (X : BasedSpace.{0}) : Prop :=
  ∀ Z : BasedSpace.{0}, IsCGWH Z → ∀ (g : C(X,Z)) (p : C(I,Z)), p 0 = g X.point →
    ∃ H : C(I × X,Z), (∀ x, H (0,x) = g x) ∧ ∀ t, H (t,X.point) = p t

def rankPointSpec : Prop :=
  ∀ {B : BU} {A : Utower} {P : Base B} {r : ℕ}, Block.Presented P r →
    T2Space (level P A r) ∧ ExtendsAtPoint (level P A r)

end IndexGeometry.TOP05.ThomFunctor.Exterior.Augmentation
