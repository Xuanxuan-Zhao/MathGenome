import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Presentability
import Mathlib.CategoryTheory.Idempotents.Basic

open CategoryTheory
namespace Specs.JointFoundations.FND08
universe w

def cardinalIndAccessibleType : Prop :=
  ∀ (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular],
    CardinalAccessibleCategory (CardinalInd A κ) κ

def cardinalIndPresentable_iffType : Prop :=
  ∀ {A : Type w} [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (P : CardinalInd A κ), CardinalPresentable P κ ↔
      ∃ a : A, Nonempty (Retract P.obj (yoneda.obj a))

def cardinalIndOfRetractType : Prop :=
  ∀ {A : Type w} [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {P : Aᵒᵖ ⥤ Type w} {a : A}, Retract P (yoneda.obj a) → IsCardinalInd A κ P

def cardinalIndRepresentableType : Prop :=
  ∀ {A : Type w} [SmallCategory A] [IsIdempotentComplete A]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (P : CardinalInd A κ),
    CardinalPresentable P κ → ∃ a : A, Nonempty (yoneda.obj a ≅ P.obj)

end Specs.JointFoundations.FND08
