import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationUnit

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open scoped Simplicial
namespace IndexGeometry.TOP05.PermutationUnionUnitSpec
open PermutationUnitSpec OrthogonalSpec ConvolutionSpec PermutationSpec
universe u

def unionUnit : Prop :=
  ∀ (P : SimSpec.{u} ⥤ Sp.{u}) (adj : P ⊣ U),
    (∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj) →
    (∀ X, cofibrant X → ∃ O, Nonempty (IsInitial O) ∧
      ∃ i : O ⟶ P.obj X, LevelSpec.cof LevelSpec.orth i) →
    ∀ (F : ℕ → SSet.{u} ⥤ SimSpec.{u}), (∀ m, F m ⊣ evaluate m) →
    HasColimitsOfSize.{u,u} SimSpec.{u} →
    HasSmallObjectArgument.{u} (boundaries F) →
    (boundaries F).rlp = PermutationSpec.trivial →
  ∀ (J : Type u) [LinearOrder J] [OrderBot J] [WellFoundedLT J]
    (G : J ⥤ SimSpec.{u}) (c : Cocone G), IsColimit c →
    (∀ i, cofibrant (G.obj i)) →
    (∀ {i j} (f : i ⟶ j), PermutationSpec.trivial.llp (G.map f)) →
    (∀ i, stable (adj.unit.app (G.obj i))) → stable (adj.unit.app c.pt)

end IndexGeometry.TOP05.PermutationUnionUnitSpec
