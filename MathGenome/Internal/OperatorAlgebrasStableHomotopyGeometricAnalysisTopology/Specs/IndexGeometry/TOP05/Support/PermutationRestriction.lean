import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationModels

open CategoryTheory
namespace IndexGeometry.TOP05.PermutationRestrictionSpec
open OrthogonalSpec ConvolutionSpec PermutationSpec
universe u

def creates : Prop :=
  (∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj) →
  ∀ {A B : Sp.{u}} (f : A ⟶ B), W f ↔ stable (U.map f)

end IndexGeometry.TOP05.PermutationRestrictionSpec
