import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RestrictedImage
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RestrictedYoneda
import Mathlib.CategoryTheory.Limits.Creates

open CategoryTheory Limits Opposite
namespace JointFoundations.FND08
open Specs.JointFoundations.FND08 (restrictedYoneda SendsSmallColimitsToLimits)
universe w u
variable {A : Type w} [SmallCategory A] {C : Type u} [Category.{w} C]
  (κ : Cardinal.{w}) [Fact κ.IsRegular] (i : A ⥤ C)

theorem representativeColimits [IsCardinalLocallyPresentable C κ] [i.Full] [i.Faithful]
    (hi : ∀ X, i.essImage X ↔ IsCardinalPresentable X κ)
    (J : Type w) [SmallCategory J] (h : HasCardinalLT (Arrow J) κ) :
    HasColimitsOfShape J A ∧ PreservesColimitsOfShape J i := by
  have aux (F : J ⥤ A) : HasColimit F ∧ PreservesColimit F i := by
    have hp := cardinalPresentable_colimit κ (F ⋙ i) _ h (colimit.isColimit _) fun j =>
      (hi _).mp ⟨F.obj j, ⟨Iso.refl _⟩⟩
    obtain ⟨a, ⟨e⟩⟩ := (hi _).mpr hp
    let : CreatesColimit F i := createsColimitOfFullyFaithfulOfIso a e
    exact ⟨hasColimit_of_created F i, inferInstance⟩
  exact ⟨⟨fun F => (aux F).1⟩, ⟨fun {F} => (aux F).2⟩⟩

theorem filteredOfTuples
    (hA : ∀ (J : Type w) [SmallCategory J], HasCardinalLT (Arrow J) κ →
      HasColimitsOfShape J A)
    (P : Aᵒᵖ ⥤ Type w) (hp : SendsSmallColimitsToLimits κ P) :
    IsCardinalFiltered (Elements P) κ where
  nonempty_cocone {J} _ F h := by
    have := hA J h
    let D := F ⋙ elementsProjection P
    obtain ⟨y, hy, _⟩ := hp h D _ (colimit.isColimit D)
      (fun j => (F.obj j).unop.val) (fun f => element_condition P (F.map f))
    refine ⟨{ pt := element P _ y
              ι := { app := fun j => elementHom P (colimit.ι D j) (hy j)
                     naturality := ?_ } }⟩
    intro j k f
    refine Eq.trans ?_ (Category.comp_id _).symm
    apply elementHom_ext
    exact colimit.w D f

omit [Fact κ.IsRegular] in
theorem tuplesOfImage
    (hC : ∀ (J : Type w) [SmallCategory J], HasCardinalLT (Arrow J) κ →
      PreservesColimitsOfShape J i)
    (P : Aᵒᵖ ⥤ Type w) (hp : (restrictedYoneda i).essImage P) :
    SendsSmallColimitsToLimits κ P := by
  obtain ⟨X, ⟨e⟩⟩ := hp
  intro J _ h F c hc x hx
  have := hC J h
  let s : Cocone (F ⋙ i) :=
    { pt := X
      ι := { app := fun j => e.inv.app _ (x j)
             naturality := by
               intro j k f
               refine Eq.trans ?_ (Category.comp_id _).symm
               exact (e.inv.naturality_apply (F.map f).op (x k)).symm.trans
                 (congrArg (e.inv.app _) (hx f)) } }
  let t := isColimitOfPreserves i hc
  refine ⟨e.hom.app _ (t.desc s), fun j => ?_, fun z hz => ?_⟩
  · refine (e.hom.naturality_apply (c.ι.app j).op (t.desc s)).symm.trans ?_
    change e.hom.app _ ((i.mapCocone c).ι.app j ≫ t.desc s) = _
    rw [t.fac]
    exact Iso.inv_hom_id_apply (e.app _) (x j)
  · have he : e.inv.app _ z = t.desc s := by
      apply t.hom_ext
      intro j
      rw [t.fac]
      exact (e.inv.naturality_apply (c.ι.app j).op z).symm.trans
        (congrArg (e.inv.app _) (hz j))
    rw [← he]
    exact (Iso.inv_hom_id_apply (e.app _) z).symm

section Realization
variable [HasColimitsOfSize.{w,w} C] (P : Aᵒᵖ ⥤ Type w) (X : C)

def elementsCocone (α : P ⟶ (restrictedYoneda i).obj X) :
    Cocone (elementsProjection P ⋙ i) where
  pt := X
  ι.app a := α.app _ a.unop.val
  ι.naturality a b f := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact (α.naturality_apply f.unop.hom b.unop.val).symm.trans
      (congrArg (α.app _) f.unop.map_val)

noncomputable def realizationEquiv :
    (colimit (elementsProjection P ⋙ i) ⟶ X) ≃ (P ⟶ (restrictedYoneda i).obj X) where
  toFun f :=
    { app := fun a => ↾fun x => colimit.ι (elementsProjection P ⋙ i) (element P a.unop x) ≫ f
      naturality := by
        intro a b g
        ext x
        let u := elementHom P (x := P.map g x) (y := x) g.unop rfl
        exact (colimit.w_assoc (elementsProjection P ⋙ i) u f).symm }
  invFun α := colimit.desc _ (elementsCocone i P X α)
  left_inv f := by
    apply colimit.hom_ext
    intro a
    rw [colimit.ι_desc]
    rfl
  right_inv α := by
    ext a x
    exact colimit.ι_desc (elementsCocone i P X α) (element P a.unop x)

end Realization

theorem restrictedImage : Specs.JointFoundations.FND08.restrictedImage.{w,u} := by
  intro A _ C _ κ _ _ i _ _ hi
  have h := representativeColimits κ i hi
  refine ⟨h, fun P => ⟨tuplesOfImage κ i (fun J _ hj => (h J hj).2) P, fun hp => ?_⟩, ?_⟩
  · apply ((restrictedYonedaRecognition κ i hi).2.2.1 P).mpr
    exact (isCardinalInd_iff κ P).mpr (filteredOfTuples κ (fun J _ hj => (h J hj).1) P hp)
  · have hn : ∀ P X Y (g : X ⟶ Y) (f : colimit (elementsProjection P ⋙ i) ⟶ X),
        realizationEquiv i P Y (f ≫ g) = realizationEquiv i P X f ≫ (restrictedYoneda i).map g := by
      intro P X Y g f
      ext a x
      exact (Category.assoc _ f g).symm
    refine ⟨_, Adjunction.adjunctionOfEquivLeft (realizationEquiv i) hn, fun P =>
      ⟨(colimit.cocone (elementsProjection P ⋙ i)).ι, ⟨colimit.isColimit _⟩, ?_⟩⟩
    intro X f a x
    unfold Adjunction.adjunctionOfEquivLeft
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    rfl

end JointFoundations.FND08
