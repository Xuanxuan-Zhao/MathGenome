import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C02_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C01_03

open CategoryTheory Opposite
namespace JointFoundations.FND08

universe w v u v' u'

private theorem restrictToRepresentations {D : Type u} [Category.{v} D]
    {F P : D ⥤ Type w} {X : Type w} (E : (F ⟶ P) ≃ X) :
    ∃ e : (F ≅ P) ≃ {x : X // ∀ B : D, Function.Bijective ((E.symm x).app B)},
      ∀ i, (e i).val = E i.hom := by
  have criterion (α : F ⟶ P) : IsIso α ↔ ∀ B, Function.Bijective (α.app B) := by
    rw [componentwise_iso]
    exact forall_congr' fun B => isIso_iff_bijective _
  let e : (F ≅ P) ≃ {x : X // ∀ B : D, Function.Bijective ((E.symm x).app B)} :=
    { toFun i := ⟨E i.hom, by
        rw [E.symm_apply_apply]
        exact (criterion _).mp i.isIso_hom⟩
      invFun x := by
        have : IsIso (E.symm x.val) := (criterion _).mpr x.property
        exact asIso (E.symm x.val)
      left_inv i := Iso.ext (E.symm_apply_apply i.hom)
      right_inv x := Subtype.ext (E.apply_symm_apply x.val) }
  exact ⟨e, fun _ => rfl⟩

private theorem compareRepresentations {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (H : C ⥤ D) [H.Full] [H.Faithful]
    {A B : C} {P : D} (i : H.obj A ≅ P) (j : H.obj B ≅ P) :
    ∃! k : A ≅ B, H.map k.hom ≫ j.hom = i.hom := by
  let k := H.preimageIso (i ≪≫ j.symm)
  have hk : H.map k.hom ≫ j.hom = i.hom := by simp [k]
  refine ⟨k, hk, fun l hl => Iso.ext (H.map_injective ?_)⟩
  exact (cancel_mono j.hom).mp (hl.trans hk.symm)

theorem presheafYoneda : Specs.JointFoundations.FND08.presheafYoneda.{w,v,u} := by
  intro C _ _ H
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro P A E
  exact ⟨fun _ => rfl,
    fun x _ f => shrinkYonedaEquiv_symm_app_shrinkYonedaObjObjEquiv_symm x f,
    fun α _ f => shrinkYonedaEquiv_naturality α f,
    fun α _ β => shrinkYonedaEquiv_comp α β,
    restrictToRepresentations E,
    fun _ i j => compareRepresentations H i j⟩

theorem covariantYoneda : Specs.JointFoundations.FND08.covariantYoneda.{w,v,u} := by
  intro C _ _ H
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro P A E
  exact ⟨fun _ => rfl,
    fun x _ f => shrinkCoyonedaEquiv_symm_app_shrinkCoyonedaObjObjEquiv_symm x f,
    fun α _ f => shrinkCoyonedaEquiv_naturality α f,
    fun α _ β => shrinkCoyonedaEquiv_comp α β,
    restrictToRepresentations E,
    fun _ i j => compareRepresentations H i j⟩

end JointFoundations.FND08
