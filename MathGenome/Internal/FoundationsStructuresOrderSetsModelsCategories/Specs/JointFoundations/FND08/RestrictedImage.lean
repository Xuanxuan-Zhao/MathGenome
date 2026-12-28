import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RestrictedYoneda

open CategoryTheory Limits Opposite
namespace Specs.JointFoundations.FND08
universe w u

/-- The Set limit property, expressed by unique realization of each
compatible tuple, also when the indexing category is empty. -/
def SendsSmallColimitsToLimits {A : Type w} [SmallCategory A]
    (κ : Cardinal.{w}) (P : Aᵒᵖ ⥤ Type w) : Prop :=
  ∀ {J : Type w} [SmallCategory J], HasCardinalLT (Arrow J) κ →
    ∀ (F : J ⥤ A) (c : Cocone F), IsColimit c →
    ∀ x : ∀ j, P.obj (op (F.obj j)),
      (∀ {j k} (f : j ⟶ k), P.map (F.map f).op (x k) = x j) →
      ∃! y : P.obj (op c.pt), ∀ j, P.map (c.ι.app j).op y = x j

def restrictedImage : Prop :=
  ∀ {A : Type w} [SmallCategory A] {C : Type u} [Category.{w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ]
    (i : A ⥤ C) [i.Full] [i.Faithful]
    (_ : ∀ X, i.essImage X ↔ IsCardinalPresentable X κ),
    (∀ (J : Type w) [SmallCategory J], HasCardinalLT (Arrow J) κ →
      HasColimitsOfShape J A ∧ PreservesColimitsOfShape J i) ∧
    (∀ P, (restrictedYoneda i).essImage P ↔ SendsSmallColimitsToLimits κ P) ∧
    ∃ (L : (Aᵒᵖ ⥤ Type w) ⥤ C) (adj : L ⊣ restrictedYoneda i),
      ∀ P, ∃ ι : (elementsProjection P ⋙ i) ⟶ (Functor.const _).obj (L.obj P),
        Nonempty (IsColimit (Cocone.mk _ ι)) ∧
        ∀ (X : C) (f : L.obj P ⟶ X) (a : A) (x : P.obj (op a)),
          (adj.homEquiv P X f).app (op a) x = ι.app (element P a x) ≫ f

end Specs.JointFoundations.FND08
