import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Categories
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Pointed

/-! Finite pointed sets for the category of operators.
The labels in Fin m.size represent the paper's 1 through m.size. -/
open CategoryTheory
namespace JointFoundations.FND08

abbrev FinStar := Specs.JointFoundations.FND08.FinStar
abbrev pointedSet := Specs.JointFoundations.FND08.pointedSet
abbrev pointedMap := Specs.JointFoundations.FND08.pointedMap
-- The category instance is already installed on the shared object type.
abbrev pointedCategory : CategoryData.{0,0} FinStar :=
  Specs.JointFoundations.FND08.pointedCategory

abbrev pointedFiber {m n : FinStar} (f : m ⟶ n) (j : Fin n.size) :=
  Specs.JointFoundations.FND08.pointedFiber f j

abbrev IsInert {m n : FinStar} (f : m ⟶ n) : Prop :=
  Specs.JointFoundations.FND08.IsInert f

abbrev IsActive {m n : FinStar} (f : m ⟶ n) : Prop :=
  Specs.JointFoundations.FND08.IsActive f

abbrev rho {n : FinStar} (j : Fin n.size) : n ⟶ (⟨1⟩ : FinStar) :=
  Specs.JointFoundations.FND08.rho j

theorem rho_inert {n : FinStar} (j : Fin n.size) : IsInert (rho j) := by
  intro k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  refine ⟨some j, ite_eq_left rfl, ?_⟩
  intro i h
  by_contra hi
  simp [rho, Specs.JointFoundations.FND08.rho, hi] at h

abbrev compositeFiber {m n p : FinStar} (f : m ⟶ n) (g : n ⟶ p) (k : Fin p.size) :
    pointedFiber (f ≫ g) k ≃ (Σ j : pointedFiber g k, pointedFiber f j.val) :=
  Specs.JointFoundations.FND08.compositeFiber f g k

end JointFoundations.FND08
