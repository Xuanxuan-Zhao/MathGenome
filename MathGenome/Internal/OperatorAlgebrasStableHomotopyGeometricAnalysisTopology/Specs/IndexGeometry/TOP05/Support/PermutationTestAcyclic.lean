import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationFiniteTests

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
namespace IndexGeometry.TOP05.PermutationUnit.Unions.Expected
open PermutationSpec PermutationUnitSpec
universe u

def testAcyclic : Prop :=
  ∀ (F : ℕ → SSet.{u} ⥤ SimSpec.{u}) [HasColimitsOfSize.{u,u} SimSpec.{u}]
    [HasSmallObjectArgument.{u} (boundaries F)],
    (boundaries F).rlp = PermutationSpec.trivial →
    ∀ S : MorphismProperty SimSpec.{u}, S ≤ PermutationSpec.trivial.llp →
    S.rlp = stableTest → ∀ {X Y : SimSpec.{u}} (i : X ⟶ Y),
    cofibrant X → S.rlp.llp i → stable i

end IndexGeometry.TOP05.PermutationUnit.Unions.Expected
