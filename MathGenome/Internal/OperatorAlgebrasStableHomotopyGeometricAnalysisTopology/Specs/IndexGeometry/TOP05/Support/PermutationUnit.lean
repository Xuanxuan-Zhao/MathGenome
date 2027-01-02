import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationModels
import Mathlib.CategoryTheory.SmallObject.Basic

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open scoped Simplicial
namespace IndexGeometry.TOP05.PermutationUnitSpec
open OrthogonalSpec ConvolutionSpec PermutationSpec
universe u

def evaluate (m : ℕ) : SimSpec.{u} ⥤ SSet.{u} where
  obj X := (X.level m).obj
  map f := (show Hom _ _ from f).app m

def boundaries (F : ℕ → SSet.{u} ⥤ SimSpec.{u}) : MorphismProperty SimSpec.{u} :=
  MorphismProperty.ofHoms (fun i : ℕ × ℕ => (F i.1).map ∂Δ[i.2].ι)

def stableUnit : Prop :=
  ∀ (P : SimSpec.{u} ⥤ Sp.{u}) (adj : P ⊣ U),
    (∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj) →
    (∀ X, cofibrant X → ∃ O, Nonempty (IsInitial O) ∧
      ∃ i : O ⟶ P.obj X, LevelSpec.cof LevelSpec.orth i) →
    ∀ (F : ℕ → SSet.{u} ⥤ SimSpec.{u}), (∀ m, F m ⊣ evaluate m) →
    HasColimitsOfSize.{u,u} SimSpec.{u} →
    HasSmallObjectArgument.{u} (boundaries F) →
    (boundaries F).rlp = PermutationSpec.trivial →
    ∀ X, cofibrant X → stable (adj.unit.app X)

end IndexGeometry.TOP05.PermutationUnitSpec
