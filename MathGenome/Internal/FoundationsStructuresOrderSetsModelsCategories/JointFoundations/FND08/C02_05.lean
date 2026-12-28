import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C02_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Elements

open CategoryTheory CategoryTheory.Limits Opposite
namespace JointFoundations.FND08

universe w v u
variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C]

noncomputable def densityCocone (P : Presheaves.{w} C) :
    Cocone (elementsProjection P ⋙ shrinkYoneda.{w}) where
  pt := P
  ι.app X := shrinkYonedaEquiv.symm X.unop.val
  ι.naturality X Y f := by
    refine Eq.trans ?_ (Category.comp_id (shrinkYonedaEquiv.symm X.unop.val)).symm
    exact (shrinkYonedaEquiv_symm_map ((elementsProjection P).map f).op Y.unop.val).symm.trans
      (congrArg shrinkYonedaEquiv.symm (element_condition P f))

/-- A cocone determines a map on elements by evaluating each leg at the identity. -/
noncomputable def densityDesc (P : Presheaves.{w} C)
    (s : Cocone (elementsProjection P ⋙ shrinkYoneda.{w})) : P ⟶ s.pt where
  app A := ↾fun x => shrinkYonedaEquiv (s.ι.app (element P A.unop x))
  naturality A B f := by
    ext x
    let g := elementHom P (x := P.map f x) (y := x) f.unop rfl
    exact (congrArg shrinkYonedaEquiv (s.w g)).symm.trans
      (shrinkYonedaEquiv_naturality (s.ι.app (element P A.unop x)) f.unop).symm

noncomputable def densityIsColimit (P : Presheaves.{w} C) :
    IsColimit (densityCocone P) where
  desc := densityDesc P
  fac s X := by
    apply shrinkYonedaEquiv.injective
    change shrinkYonedaEquiv (shrinkYonedaEquiv.symm X.unop.val ≫ densityDesc P s) = _
    rw [shrinkYonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  uniq s m h := by
    ext A x
    have e := congrArg shrinkYonedaEquiv (h (element P A.unop x))
    change shrinkYonedaEquiv (shrinkYonedaEquiv.symm x ≫ m) = _ at e
    rw [shrinkYonedaEquiv_comp, Equiv.apply_symm_apply] at e
    exact e

theorem presheafDensity : Specs.JointFoundations.FND08.presheafDensity.{w,v,u} := by
  intro C _ _ P
  exact ⟨(densityCocone P).ι, fun _ _ => rfl, ⟨densityIsColimit P⟩⟩

noncomputable def elementsToSlice (B : C) :
    Elements (shrinkYoneda.{w}.obj B) ⥤ Over B where
  obj X := Over.mk (shrinkYonedaObjObjEquiv X.unop.val)
  map {X Y} f := Over.homMk f.unop.hom.unop (by
    exact (shrinkYonedaObjObjEquiv_obj_map f.unop.hom Y.unop.val).symm.trans
      (congrArg shrinkYonedaObjObjEquiv f.unop.map_val))
  map_id _ := by apply Over.OverMorphism.ext; rfl
  map_comp _ _ := by apply Over.OverMorphism.ext; rfl

theorem elementsOfRepresentable :
    Specs.JointFoundations.FND08.elementsOfRepresentable.{w,v,u} := by
  intro C _ _ B
  let P := shrinkYoneda.{w}.obj B
  let G : Over B → Elements P := fun X =>
    element P X.left (shrinkYonedaObjObjEquiv.symm X.hom)
  have left : Function.LeftInverse G (elementsToSlice.{w} B).obj := by
    intro X
    change element P X.unop.obj.unop
      (shrinkYonedaObjObjEquiv.symm (shrinkYonedaObjObjEquiv X.unop.val)) = X
    rw [Equiv.symm_apply_apply]
  have right : Function.RightInverse G (elementsToSlice.{w} B).obj := by
    intro X
    change Over.mk (shrinkYonedaObjObjEquiv ((shrinkYonedaObjObjEquiv.{w} (Y := op X.left)).symm X.hom)) = X
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨elementsToSlice.{w} B, ⟨left.injective, right.surjective⟩, ?_, ?_, rfl, ?_⟩
  · constructor
    intro X Y f
    have h : P.map f.left.op Y.unop.val = X.unop.val := by
      apply shrinkYonedaObjObjEquiv.injective
      exact (shrinkYonedaObjObjEquiv_obj_map f.left.op Y.unop.val).trans (Over.w f)
    exact ⟨elementHom P f.left h, Over.OverMorphism.ext rfl⟩
  · constructor
    intro X Y f g e
    exact elementHom_ext P (congrArg (fun a => a.left) e)
  · intro A f
    exact right (Over.mk f)

end JointFoundations.FND08
