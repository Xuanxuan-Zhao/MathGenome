import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C01_04

open CategoryTheory Opposite
namespace JointFoundations.FND08

universe v₁ v₂ v₃ u₁ u₂ u₃

theorem commaCoordinates : Specs.JointFoundations.FND08.commaCoordinates.{v₁,v₂,v₃,u₁,u₂,u₃} := by
  intro A _ B _ C _ P Q
  refine ⟨fun X => ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, fun X Y s => ⟨rfl, rfl⟩,
    fun X Y Z s t => ⟨rfl, rfl⟩⟩
  intro X Y f g
  constructor
  · intro h
    exact ⟨⟨f, g, h.symm⟩, ⟨rfl, rfl⟩, fun t ht => Comma.hom_ext _ _ ht.1 ht.2⟩
  · rintro ⟨s, ⟨rfl, rfl⟩, _⟩
    exact s.w.symm

theorem sliceTriangles : Specs.JointFoundations.FND08.sliceTriangles.{v₃,u₃} := by
  intro C _ c
  refine ⟨rfl, fun X => rfl, ?_⟩
  intro X Y
  exact ⟨{ toFun := fun s => ⟨s.left, Over.w s⟩
           invFun := fun f => Over.homMk f.val f.property
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl }, fun _ => rfl, fun _ => rfl⟩

theorem cosliceTriangles : Specs.JointFoundations.FND08.cosliceTriangles.{v₃,u₃} := by
  intro C _ c
  refine ⟨rfl, fun X => rfl, ?_⟩
  intro X Y
  exact ⟨{ toFun := fun s => ⟨s.right, Under.w s⟩
           invFun := fun f => Under.homMk f.val f.property
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl }, fun _ => rfl, fun _ => rfl⟩

theorem commaReversal : Specs.JointFoundations.FND08.commaReversal.{v₁,v₂,v₃,u₁,u₂,u₃} := by
  intro A _ B _ C _ P Q
  exact ⟨fun X => rfl, fun X Y s => ⟨rfl, rfl⟩, rfl, rfl⟩

end JointFoundations.FND08
