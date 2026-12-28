import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanTest

namespace Specs.JointFoundations.FND08
universe u

def smallSimplicesType := ∀ (T : TopCat.{u}), Set (Set T) → (Singular.obj T).Subcomplex

def smallSimplices (T : TopCat.{u}) (U : Set (Set T)) : (Singular.obj T).Subcomplex where
  obj n := {x | ∃ V ∈ U, ∀ w, T.toSSetObjEquiv n x w ∈ V}
  map f := by
    rintro x ⟨V,hV,h⟩
    exact ⟨V,hV,fun w => h (w.map f.unop.toOrderHom)⟩

def smallSimplicesKanTestType : Prop :=
  ∀ (T : TopCat.{u}) (U : Set (Set T)), (∀ V ∈ U, IsOpen V) →
    (∀ x : T, ∃ V ∈ U, x ∈ V) → KanTest (smallSimplices T U).ι

end Specs.JointFoundations.FND08
