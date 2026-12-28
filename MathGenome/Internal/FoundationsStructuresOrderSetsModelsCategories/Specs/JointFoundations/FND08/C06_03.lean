import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.SheafLimits
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C06_02

open CategoryTheory CategoryTheory.Limits
namespace Specs.JointFoundations.FND08

universe i j u v w

/-- Both the vertex and the structure arrows of the sheaf colimit are specified. -/
def SheafColimitFormula {K : Type i} [Category.{j} K] {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (F : K ⥤ SetSheaves.{max u v w} J) : Prop :=
  let U := sheafToPresheaf J (Type (max u v w))
  let A := plusPlusSheaf J (Type (max u v w))
  let ev := evaluation Cᵒᵖ (Type (max u v w))
  HasColimit (F ⋙ U) ∧ (∀ X, PreservesColimit (F ⋙ U) (ev.obj X)) ∧
  HasColimit F ∧
  ∀ s : Cocone (F ⋙ U), IsColimit s →
    ∃ t : Cocone F, Nonempty (IsColimit t) ∧
      ∃ e : t.pt = A.obj s.pt, ∀ k,
        U.map (t.ι.app k ≫ eqToHom e) =
          s.ι.app k ≫ (sitePlusUnit J).app s.pt ≫
            (sitePlusUnit J).app ((sitePlus J).obj s.pt)

def SheafColimits : Prop :=
  ∀ {K : Type i} [Category.{j} K] {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (F : K ⥤ SetSheaves.{max u v w} J),
    (∀ X, HasColimit ((F ⋙ sheafToPresheaf J (Type (max u v w))) ⋙
      (evaluation Cᵒᵖ (Type (max u v w))).obj X)) →
    SheafColimitFormula.{i,j,u,v,w} J F

def SmallSheafColimits : Prop :=
  ∀ {K : Type (max u v w)} [SmallCategory K] {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (F : K ⥤ SetSheaves.{max u v w} J),
    SheafColimitFormula.{max u v w,max u v w,u,v,w} J F

def LimitsAndColimitsOfSheaves : Prop :=
  SheafLimits.{i,j,u,v,w} ∧ SmallSheafLimits.{u,v,w} ∧
  SheafColimits.{i,j,u,v,w} ∧ SmallSheafColimits.{u,v,w}

end Specs.JointFoundations.FND08
