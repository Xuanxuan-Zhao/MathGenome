import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationUnit

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open scoped Simplicial
namespace IndexGeometry.TOP05.PermutationUnitSpec
open OrthogonalSpec ConvolutionSpec PermutationSpec
universe u

def freeUnit : Prop :=
  ∀ (P : SimSpec.{u} ⥤ Sp.{u}) (adj : P ⊣ U),
    (∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj) →
    (∀ X, cofibrant X → ∃ O, Nonempty (IsInitial O) ∧
      ∃ i : O ⟶ P.obj X, LevelSpec.cof LevelSpec.orth i) →
    ∀ (F : ℕ → SSet.{u} ⥤ SimSpec.{u}), (∀ m, F m ⊣ evaluate m) →
    HasColimitsOfSize.{u,u} SimSpec.{u} →
    HasSmallObjectArgument.{u} (boundaries F) →
    (boundaries F).rlp = PermutationSpec.trivial →
    ∀ (m : ℕ) (K : SSet.{u}), stable (adj.unit.app ((F m).obj K))

end IndexGeometry.TOP05.PermutationUnitSpec
