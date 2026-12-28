import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.WideModel

open CategoryTheory SSet
open scoped Simplicial
namespace Specs.JointFoundations.FND08.Wide
universe u

def Contraction : Prop := ∀ n,
  (∃ s : PQ.Q.{u}.obj n ⟶ W.obj n,
    s ≫ pinch.app n = 𝟙 _ ∧ SimpliciallyHomotopic (𝟙 _) (pinch.app n ≫ s)) ∧
  ∃ x : (W.{u}.obj n) _⦋0⦌, SimpliciallyHomotopic (𝟙 (W.obj n)) (SSet.const x)

end Specs.JointFoundations.FND08.Wide
