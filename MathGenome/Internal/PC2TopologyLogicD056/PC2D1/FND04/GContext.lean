import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GContext

open CategoryTheory
universe u
namespace PC2D1.FND04.GContext

theorem terminal : Expected.terminal.{u} := by
  intro G
  refine ⟨(Functor.const G).obj (Discrete.mk PUnit.unit), trivial, ?_⟩
  intro w _
  refine CategoryTheory.Functor.ext (fun x => ?_) ?_
  · exact Discrete.ext (Subsingleton.elim _ _)
  · intro X Y f
    have thin : Quiver.IsThin (Discrete PUnit.{u+1}) := fun _ _ => inferInstance
    exact @Subsingleton.elim _ (thin (w.obj X) (w.obj Y)) _ _

theorem laws : Expected.laws.{u} := by
  intro G A
  refine ⟨?_, ?_, ?_⟩
  · intro x y f
    simp only [← A.map_comp, IsIso.hom_inv_id, IsIso.inv_hom_id, A.map_id, and_self]
  · intro X Y f
    exact ⟨Category.id_comp f, Category.comp_id f, (arrowIso A f).hom_inv_id,
      (arrowIso A f).inv_hom_id, rfl⟩
  · intro X Y Z W f g h
    exact ⟨Category.assoc f g h, rfl, rfl⟩

theorem correspondence : Expected.correspondence.{u} := by
  intro G H K A
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem substitution : Expected.substitution.{u} := by
  intro G H K A
  exact ⟨rfl, fun _ => rfl, rfl, fun _ _ => ⟨rfl, fun _ => rfl, rfl, rfl⟩⟩

end PC2D1.FND04.GContext
