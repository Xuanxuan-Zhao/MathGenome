import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.DerivedHom

open CategoryTheory HomotopicalAlgebra DerivedFormalization.Model

namespace Specs.JointFoundations.FND08.DerivedAdjunction
universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [ModelCategory C] [ModelCategory D] {L : C ⥤ D} {U : D ⥤ C}

/-- An adjunction on the homotopy categories, with its action on representatives. -/
structure Data (adj : L ⊣ U) (c : Replacement C) (d : Replacement D) where
  F : BifibrantObject.HoCat C ⥤ BifibrantObject.HoCat D
  G : BifibrantObject.HoCat D ⥤ BifibrantObject.HoCat C
  a : c.localization ⋙ F ≅ (c.Q ⋙ L) ⋙ d.localization
  b : d.localization ⋙ G ≅ (d.R ⋙ U) ⋙ c.localization
  derived : F ⊣ G
  formula (X : C) (Y : D) (f : L.obj (c.Q.obj X) ⟶ d.R.obj Y)
      (k : F.obj (c.localization.obj X) ⟶ d.localization.obj Y) :
    k ≫ d.localization.map (d.i.app Y) = a.hom.app X ≫ d.localization.map f →
      c.localization.map (c.p.app X) ≫ derived.homEquiv _ _ k ≫ b.hom.app Y =
        c.localization.map (adj.homEquiv _ _ f)

def derivedAdjunction : Prop :=
  ∀ {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [ModelCategory C] [ModelCategory D] {L : C ⥤ D} {U : D ⥤ C}
    (adj : L ⊣ U), IsQuillen adj → ∀ (c : Replacement C) (d : Replacement D),
      Nonempty (Data adj c d)

end Specs.JointFoundations.FND08.DerivedAdjunction
