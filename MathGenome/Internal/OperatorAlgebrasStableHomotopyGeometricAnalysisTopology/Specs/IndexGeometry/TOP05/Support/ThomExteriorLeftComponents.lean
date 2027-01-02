import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorDerived

open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec

def leftComponentDetectionSpec : Prop :=
  ∀ {B : BU} (M : Realization B), M.Invariance →
    ∀ (P : Base B) (Z : ThomFunctorSpec.H) (f g : M.T P ⟶ Z),
      (∀ (Q : Base B) [PathConnectedSpace Q.X] (u : ThomFunctorSpec.Over Q P),
        M.arrow u ≫ f = M.arrow u ≫ g) → f = g

end IndexGeometry.TOP05.ThomFunctor.Exterior
