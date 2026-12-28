import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Enriched

open CategoryTheory MonoidalCategory BraidedCategory
open Specs.JointFoundations.FND08 (underlying ActsOnElements vComposite vIdentity setCategory
  selfComp selfUnit rightEval)
noncomputable section
namespace JointFoundations.FND08
universe v u w t r

theorem underlyingLaws : Specs.JointFoundations.FND08.underlyingLaws := by
  intro V _ _ _ A P
  refine ⟨fun a => Category.id_comp (P.id a), ?_⟩
  intro a b c f g
  change ((λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g)) ≫ (β_ _ _).hom ≫ P.comp a b c = _
  rw [Category.assoc, braiding_naturality_assoc, braiding_tensorUnit_left,
    Category.assoc, Iso.inv_hom_id_assoc, unitors_inv_equal]

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  {A : Type w} [P : VCategory V A] {B : Type t} [Q : VCategory V B]

def ordinaryFunctor (F : VFunctor V A B) :
    letI := underlying V A
    letI := underlying V B
    A ⥤ B :=
  letI := toEnriched V A P
  letI := toEnriched V B Q
  (enrichedFunctorEquiv V A B F).forget

private theorem action_unique (F : VFunctor V A B) :
    letI := underlying V A
    letI := underlying V B
    ∀ H, ActsOnElements V F H → H = ordinaryFunctor V F := by
  rintro ⟨obj, map, h, k⟩ ⟨ho, hm⟩
  change obj = F.obj at ho
  subst obj
  let _ := underlying V A
  let _ := underlying V B
  have he : @map = @(ordinaryFunctor V F).map := by
    funext a b f
    exact eq_of_heq (hm a b f)
  subst map
  rfl

theorem underlyingFunctors : Specs.JointFoundations.FND08.underlyingFunctors := by
  intro V _ _ _ A P B Q C R
  refine ⟨⟨rfl, ?_⟩, fun F => ⟨ordinaryFunctor V F, ⟨rfl, fun _ _ _ => HEq.rfl⟩,
    action_unique V F⟩, ?_⟩
  · intro a b f
    exact heq_of_eq (Category.comp_id f).symm
  · intro F G H K h k
    rw [action_unique V F H h, action_unique V G K k]
    exact ⟨rfl, fun a b f => heq_of_eq (Category.assoc f (F.map a b) (G.map _ _))⟩

theorem cartesianRecovery : Specs.JointFoundations.FND08.cartesianRecovery := by
  constructor
  · intro A
    let e : VCategory (Type _) A ≃ EnrichedCategory (Type _) A :=
      ⟨toEnriched _ A, ofEnriched _ A, (enrichedRoundTrips _ A).2, (enrichedRoundTrips _ A).1⟩
    exact (e.trans (enrichedCategoryTypeEquivCategory A)).bijective
  · intro A P B Q
    let _ := toEnriched (Type _) A P
    let _ := toEnriched (Type _) B Q
    refine ⟨?_, fun _ => rfl, fun _ _ _ _ _ => rfl,
      (enrichedFunctorEquiv _ A B).trans enrichedFunctorTypeEquivFunctor,
      fun _ => ⟨rfl, fun _ _ _ => HEq.rfl⟩⟩
    intro a b
    constructor
    · intro f g h
      ext ⟨⟩
      exact h
    · intro f
      exact ⟨↾fun _ => f, rfl⟩

section Closed
variable {V} [MonoidalClosed V]

private lemma eval_ext {T X Y : V} {f g : T ⟶ InternalHom X Y}
    (h : f ▷ X ≫ rightEval X Y = g ▷ X ≫ rightEval X Y) : f = g :=
  (RightTensorHomEquiv T X Y).symm.injective h

private lemma eval_unit (X : V) : selfUnit X ▷ X ≫ rightEval X X = (λ_ X).hom :=
  (RightTensorHomEquiv _ X X).symm_apply_apply _

private lemma eval_comp (X Y Z : V) :
    selfComp X Y Z ▷ X ≫ rightEval X Z =
      (α_ _ _ _).hom ≫ _ ◁ rightEval X Y ≫ rightEval Y Z :=
  (RightTensorHomEquiv _ X Z).symm_apply_apply _

@[instance_reducible] def closedEnrichment (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [SymmetricCategory V] [MonoidalClosed V] : VCategory V V where
  Hom := InternalHom
  id := selfUnit
  comp := selfComp
  left_unit X Y := by
    apply eval_ext
    simp only [comp_whiskerRight, Category.assoc, eval_comp, id_whiskerRight, Category.id_comp]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, eval_unit,
      leftUnitor_naturality]
    simp
  right_unit X Y := by
    apply eval_ext
    simp only [comp_whiskerRight, Category.assoc, eval_comp, id_whiskerRight, Category.id_comp]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, eval_unit, triangle_assoc]
    simp
  assoc W X Y Z := by
    apply eval_ext
    simp only [comp_whiskerRight, Category.assoc, eval_comp]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, eval_comp,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, eval_comp]
    simp

end Closed

theorem selfEnrichment : Specs.JointFoundations.FND08.selfEnrichment := by
  intro V _ _ _ _
  exact ⟨closedEnrichment V, rfl, HEq.rfl, HEq.rfl⟩

end JointFoundations.FND08
