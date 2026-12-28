import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RestrictedYoneda
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.IndElements
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D02_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C01_03
import Mathlib.CategoryTheory.Limits.FullSubcategory

open CategoryTheory Limits Opposite
namespace JointFoundations.FND08
open Specs.JointFoundations.FND08 (restrictedYoneda)
universe w u
variable {A : Type w} [SmallCategory A] {C : Type u} [Category.{w} C]
  (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
  (i : A ⥤ C) [i.Full] [i.Faithful]
  (hi : ∀ X, i.essImage X ↔ IsCardinalPresentable X κ)

set_option backward.defeqAttrib.useBackward true in
omit [i.Full] [i.Faithful] in
theorem restrictedElementsEquivalence (X : C) :
    ∃ e : Elements ((restrictedYoneda i).obj X) ≌ CostructuredArrow i X,
      Nonempty (e.functor ⋙ CostructuredArrow.proj i X ≅
        elementsProjection ((restrictedYoneda i).obj X)) := by
  let P := (restrictedYoneda i).obj X
  let E : Elements P ⥤ CostructuredArrow i X :=
    { obj := fun x => CostructuredArrow.mk (Y := x.unop.obj.unop) x.unop.val
      map := fun f => CostructuredArrow.homMk f.unop.hom.unop f.unop.map_val
      map_id := fun _ => by ext; rfl
      map_comp := fun _ _ => by ext; rfl }
  have : E.Full := ⟨fun {x y} f =>
    ⟨elementHom P f.left (CostructuredArrow.w f), by ext; rfl⟩⟩
  have : E.Faithful := ⟨fun h =>
    elementHom_ext P (congrArg (CostructuredArrow.proj i X).map h)⟩
  have : E.EssSurj := ⟨fun f =>
    ⟨element P f.left f.hom, ⟨CostructuredArrow.isoMk (Iso.refl _) (by simp [E])⟩⟩⟩
  have : E.IsEquivalence := {}
  exact ⟨E.asEquivalence, ⟨Iso.refl _⟩⟩

include hi in
theorem densePresentableRepresentatives :
    i.IsDense ∧ ∀ X, IsCardinalFiltered (CostructuredArrow i X) κ := by
  let Q := isCardinalPresentable C κ
  let L := Q.lift i (fun a => (hi _).mp ⟨a, ⟨Iso.refl _⟩⟩)
  have : L.EssSurj := by
    constructor
    intro Y
    obtain ⟨a, ⟨e⟩⟩ := (hi Y.obj).mpr Y.property
    exact ⟨a, ⟨Q.isoMk e⟩⟩
  have : L.IsEquivalence := {}
  refine ⟨inferInstanceAs (L ⋙ Q.ι).IsDense, fun X => ?_⟩
  exact IsCardinalFiltered.of_equivalence κ
    (CostructuredArrow.pre L Q.ι X).asEquivalence.symm

include hi in
omit [IsCardinalAccessibleCategory C κ] [i.Full] [i.Faithful] in
theorem restrictedYonedaPreserves (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ] :
    PreservesColimitsOfShape J (restrictedYoneda i) := by
  refine ⟨fun {D} => ⟨fun {c} hc => ⟨evaluationJointlyReflectsColimits _ fun a => ?_⟩⟩⟩
  have : IsCardinalPresentable (i.obj a.unop) κ :=
    (hi _).mp ⟨a.unop, ⟨Iso.refl _⟩⟩
  have := preservesColimitsOfShape_of_isCardinalPresentable (i.obj a.unop) κ J
  exact isColimitOfPreserves (coyoneda.obj (op (i.obj a.unop))) hc

def restrictedYonedaComparison :
    Presheaf.restrictedULiftYoneda.{w} i ≅ restrictedYoneda i :=
  Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{w,w} (C := C))
    ((Functor.whiskeringLeft _ _ _).obj i.op)

noncomputable def restrictedYonedaOnRepresentatives :
    i ⋙ restrictedYoneda i ≅ yoneda :=
  Functor.isoWhiskerLeft i (restrictedYonedaComparison i).symm ≪≫
    (Functor.FullyFaithful.ofFullyFaithful i).compUliftYonedaCompWhiskeringLeft ≪≫
    uliftYonedaIsoYoneda.{w,w}

theorem restrictedYonedaRecognition :
    Specs.JointFoundations.FND08.restrictedYonedaRecognition.{w,u} := by
  intro A _ C _ κ _ _ i _ _ hi
  obtain ⟨hd, hf⟩ := densePresentableRepresentatives κ i hi
  have full := Functor.Full.of_iso (restrictedYonedaComparison i)
  have faithful := Functor.Faithful.of_iso (restrictedYonedaComparison i)
  have ind (X : C) : IsCardinalInd A κ ((restrictedYoneda i).obj X) := by
    obtain ⟨e, _⟩ := restrictedElementsEquivalence i X
    have := hf X
    exact (isCardinalInd_iff κ _).mpr (IsCardinalFiltered.of_equivalence κ e.symm)
  refine ⟨full, faithful, fun P => ?_, fun X =>
    ⟨ind X, restrictedElementsEquivalence i X, hf X, ⟨i.denseAt X⟩⟩⟩
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    obtain ⟨J, hJ, fJ, ⟨p⟩⟩ := ind X
    exact ⟨J, hJ, fJ, ⟨p.ofIso e⟩⟩
  · rintro ⟨J, hJ, fJ, ⟨p⟩⟩
    have := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    have := restrictedYonedaPreserves κ i hi J
    apply (restrictedYoneda i).essImage.prop_of_isColimit p.isColimit
    intro j
    obtain ⟨a, ⟨e⟩⟩ := p.prop_diag_obj j
    exact ⟨i.obj a, ⟨(restrictedYonedaOnRepresentatives i).app a ≪≫ e⟩⟩

end JointFoundations.FND08
