import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.WideModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cells
import Mathlib.CategoryTheory.Limits.Presheaf

open CategoryTheory SSet
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.Models
universe u

abbrev Diagram := SimplexCategory ⥤ SSet.{u}
def LType := Diagram.{u} → (SSet.{u} ⥤ SSet.{u})
def L (C : Diagram.{u}) : SSet.{u} ⥤ SSet.{u} := stdSimplex.leftKanExtension C
def R (C : Diagram.{u}) : SSet.{u} ⥤ SSet.{u} := Presheaf.restrictedULiftYoneda.{0} C
def unitType := ∀ C : Diagram.{u}, C ⟶ stdSimplex ⋙ L C
def unit (C : Diagram.{u}) : C ⟶ stdSimplex ⋙ L C := stdSimplex.leftKanExtensionUnit C
instance (C : Diagram.{u}) : (L C).IsLeftKanExtension (unit C) :=
  inferInstanceAs (Functor.IsLeftKanExtension _ (stdSimplex.leftKanExtensionUnit C))

def projectionType := ∀ {C : Diagram.{u}}, (C ⟶ stdSimplex) → (L C ⟶ 𝟭 SSet)
def projection {C : Diagram.{u}} (q : C ⟶ stdSimplex) : L C ⟶ 𝟭 SSet :=
  (L C).descOfIsLeftKanExtension (unit C) (𝟭 SSet) (q ≫ stdSimplex.rightUnitor.inv)

def Comparison {C : Diagram.{u}} (q : C ⟶ stdSimplex) : Prop :=
  Nonempty (Functor.LeftExtension.mk (L C) (unit C)).IsPointwiseLeftKanExtension ∧
  Nonempty (L C ⊣ R C) ∧ IsIso (unit C) ∧ (L C).PreservesMonomorphisms ∧
  (∀ n, (unit C).app n ≫ (projection q).app (stdSimplex.obj n) = q.app n) ∧
  IsIso ((projection q).app Δ[0])

def modelAdjunction : Prop :=
  Comparison PQ.proj.{u} ∧ Comparison (Wide.pinch.{u} ≫ PQ.proj)
end Specs.JointFoundations.FND08.Models
