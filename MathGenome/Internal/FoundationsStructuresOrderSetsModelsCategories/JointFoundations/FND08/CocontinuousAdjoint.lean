import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CocontinuousAdjoint
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RestrictedImage
import Mathlib.CategoryTheory.Adjunction.Limits

open CategoryTheory Limits Opposite
namespace JointFoundations.FND08
open Specs.JointFoundations.FND08 (restrictedYoneda)
universe w u v z
variable {A : Type w} [SmallCategory A] {C : Type u} [Category.{w} C]
  {D : Type v} [Category.{w} D] (i : A ⥤ C) (F : C ⥤ D)

private def restrictArrow {X : C} {Y : D} (g : F.obj X ⟶ Y) :
    (restrictedYoneda i).obj X ⟶ (restrictedYoneda (i ⋙ F)).obj Y where
  app a := ↾fun f => F.map f ≫ g
  naturality := by
    intro a b f
    ext x
    exact (F.map_comp (i.map f.unop) x ▸ Category.assoc (F.map (i.map f.unop)) (F.map x) g :
      F.map (i.map f.unop ≫ x) ≫ g = _)

set_option backward.defeqAttrib.useBackward true in
private theorem restrictBijective [PreservesColimitsOfSize.{w,w} F]
    {X : C} (h : i.DenseAt X) (Y : D) :
    Function.Bijective (restrictArrow i F (X := X) (Y := Y)) := by
  let t := isColimitOfPreserves F (i.denseAtEquiv X h)
  constructor
  · intro g g' he
    apply t.hom_ext
    intro j
    change F.map (𝟙 _ ≫ j.hom) ≫ g = F.map (𝟙 _ ≫ j.hom) ≫ g'
    rw [Category.id_comp]
    exact congrArg (fun α => α.app (op j.left) j.hom) he
  · intro α
    let s : Cocone ((CostructuredArrow.proj i X ⋙ i) ⋙ F) :=
      { pt := Y
        ι := { app := fun j => α.app (op j.left) j.hom
               naturality := by
                 intro j k f
                 refine Eq.trans ?_ (Category.comp_id _).symm
                 exact (α.naturality_apply f.left.op k.hom).symm.trans
                   (congrArg (α.app _) (CostructuredArrow.w f)) } }
    refine ⟨t.desc s, ?_⟩
    ext a x
    have eq := t.fac s (CostructuredArrow.mk (Y := a.unop) x)
    change F.map (𝟙 _ ≫ x) ≫ t.desc s = α.app a x at eq
    rw [Category.id_comp] at eq
    exact eq

private theorem fromRepresentatives [PreservesColimitsOfSize.{w,w} F]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ]
    [i.Full] [i.Faithful] (hi : ∀ X, i.essImage X ↔ IsCardinalPresentable X κ) :
    F.IsLeftAdjoint := by
  obtain ⟨hfull, hfaith, _, hd⟩ := restrictedYonedaRecognition κ i hi
  obtain ⟨hc, him, _⟩ := restrictedImage κ i hi
  have repr (Y : D) : ∃ R : C, Nonempty ((restrictedYoneda i).obj R ≅
      (restrictedYoneda (i ⋙ F)).obj Y) := by
    apply (him _).mpr
    refine tuplesOfImage κ (i ⋙ F) ?_ _ ⟨Y, ⟨Iso.refl _⟩⟩
    intro J _ h
    have := (hc J h).2
    infer_instance
  choose R hR using repr
  let e := fun Y => (hR Y).some
  have bij (X : C) (Y : D) := restrictBijective i F (hd X).2.2.2.some Y
  let b (X : C) (Y : D) : (X ⟶ R Y) ≃
      ((restrictedYoneda i).obj X ⟶ (restrictedYoneda (i ⋙ F)).obj Y) :=
    (Functor.FullyFaithful.ofFullyFaithful (restrictedYoneda i)).homEquiv.trans
      (e Y).homToEquiv
  let d (X : C) (Y : D) : (F.obj X ⟶ Y) ≃ (X ⟶ R Y) :=
    (Equiv.ofBijective _ (bij X Y)).trans (b X Y).symm
  have eq (X : C) (Y : D) (g : F.obj X ⟶ Y) :
      (restrictedYoneda i).map (d X Y g) ≫ (e Y).hom = restrictArrow i F g :=
    (b X Y).apply_symm_apply _
  refine ⟨_, ⟨Adjunction.adjunctionOfEquivRight d ?_⟩⟩
  intro X' X Y f g
  apply (b X' Y).injective
  change (restrictedYoneda i).map (d X' Y _) ≫ (e Y).hom =
    (restrictedYoneda i).map (f ≫ d X Y g) ≫ (e Y).hom
  rw [eq, Functor.map_comp, Category.assoc, eq]
  ext a x
  change F.map x ≫ F.map f ≫ g = F.map (x ≫ f) ≫ g
  rw [F.map_comp, Category.assoc]

theorem cocontinuousAdjoint :
    Specs.JointFoundations.FND08.cocontinuousAdjoint.{w,u,v,z} := by
  intro C _ _ D _ _ F
  constructor
  · intro h
    infer_instance
  intro h
  obtain ⟨κ, hκ, hC⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  let Q := isCardinalPresentable C κ
  have : EssentiallySmall.{w} Q.FullSubcategory :=
    essentiallySmall_cardinalPresentables C κ inferInstance
  let E := equivSmallModel.{w} Q.FullSubcategory
  let i := E.inverse ⋙ Q.ι
  apply (Functor.isLeftAdjoint_comp_iff_left F (ShrinkHoms.equivalence.{w} D).functor).mp
  apply fromRepresentatives i _ κ
  intro X
  constructor
  · rintro ⟨a, ⟨e⟩⟩
    exact Q.prop_of_iso e (E.inverse.obj a).property
  · intro hx
    let x : Q.FullSubcategory := ⟨X, hx⟩
    exact ⟨E.functor.obj x, ⟨Q.ι.mapIso (E.unitIso.app x).symm⟩⟩

end JointFoundations.FND08
