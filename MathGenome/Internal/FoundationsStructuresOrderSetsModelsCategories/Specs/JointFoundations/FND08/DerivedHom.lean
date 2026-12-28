import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_01
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Model.QuillenAdjunction

open CategoryTheory HomotopicalAlgebra DerivedFormalization.Model

namespace Specs.JointFoundations.FND08.DerivedHom

universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [ModelCategory C] [ModelCategory D] {L : C ⥤ D} {U : D ⥤ C}

def quillen_iff_right : Prop :=
  ∀ {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [ModelCategory C] [ModelCategory D] {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U),
    IsQuillen adj ↔ fibrations D ≤ (fibrations C).inverseImage U ∧
      trivialFibrations D ≤ (trivialFibrations C).inverseImage U

/-- The comparisons P and I record the inverses of the localized replacement maps. -/
structure Data (adj : L ⊣ U) (c : Replacement C) (d : Replacement D) where
  F : BifibrantObject.HoCat C ⥤ BifibrantObject.HoCat D
  G : BifibrantObject.HoCat D ⥤ BifibrantObject.HoCat C
  a : c.localization ⋙ F ≅ (c.Q ⋙ L) ⋙ d.localization
  b : d.localization ⋙ G ≅ (d.R ⋙ U) ⋙ c.localization
  P : c.Q ⋙ c.localization ≅ c.localization
  I : d.localization ≅ d.R ⋙ d.localization
  P_hom (X : C) : P.hom.app X = c.localization.map (c.p.app X)
  I_hom (Y : D) : I.hom.app Y = d.localization.map (d.i.app Y)
  H (X : C) (Y : D) : (F.obj (c.localization.obj X) ⟶ d.localization.obj Y) ≃
    (c.localization.obj X ⟶ G.obj (d.localization.obj Y))
  naturality {X' X : C} {Y Y' : D} (u : X' ⟶ X) (v : Y ⟶ Y')
      (k : F.obj (c.localization.obj X) ⟶ d.localization.obj Y) :
    H X' Y' (F.map (c.localization.map u) ≫ k ≫ d.localization.map v) =
      c.localization.map u ≫ H X Y k ≫ G.map (d.localization.map v)
  formula (X : C) (Y : D) (f : L.obj (c.Q.obj X) ⟶ d.R.obj Y) :
    H X Y (a.hom.app X ≫ d.localization.map f ≫ I.inv.app Y) =
      P.inv.app X ≫ c.localization.map (adj.homEquiv _ _ f) ≫ b.inv.app Y
  represents (X : C) (Y : D) (k : F.obj (c.localization.obj X) ⟶ d.localization.obj Y) :
    ∃ f : L.obj (c.Q.obj X) ⟶ d.R.obj Y, a.hom.app X ≫ d.localization.map f ≫ I.inv.app Y = k
  unique (X : C) (Y : D) (f g : L.obj (c.Q.obj X) ⟶ d.R.obj Y) :
    a.hom.app X ≫ d.localization.map f ≫ I.inv.app Y =
      a.hom.app X ≫ d.localization.map g ≫ I.inv.app Y ↔ LeftHomotopic f g

def derivedHom : Prop :=
  ∀ {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [ModelCategory C] [ModelCategory D] {L : C ⥤ D} {U : D ⥤ C}
    (adj : L ⊣ U), IsQuillen adj → ∀ (c : Replacement C) (d : Replacement D),
      Nonempty (Data adj c d)

end Specs.JointFoundations.FND08.DerivedHom
