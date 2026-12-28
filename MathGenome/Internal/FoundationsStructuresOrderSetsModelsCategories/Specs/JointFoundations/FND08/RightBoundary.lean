import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanContract

open CategoryTheory Limits SSet
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

def rightBoundaryType : Prop :=
  ∀ (m : ℕ) {X : SSet.{u}} (p : X ⟶ Δ[m]), IsRightFibration p →
    let F := pullback p (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (m+1))) :
      Δ[0] ⟶ Δ[m])
    (∃ v : F _⦋0⦌, SimpliciallyHomotopic (𝟙 F) (SSet.const v)) →
    ∀ a : (∂Δ[m] : SSet) ⟶ X, a ≫ p = ∂Δ[m].ι →
      ∃ z : Δ[m] ⟶ X, ∂Δ[m].ι ≫ z = a ∧ z ≫ p = 𝟙 _

end Specs.JointFoundations.FND08
