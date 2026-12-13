import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSlice

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Etale.Derived
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.Etale.Coefficients
variable (R : Type u) [CommRing R] (X : Scheme.{u})
abbrev underlying := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}

instance compose : X.smallEtaleTopology.HasSheafCompose (underlying R) where
  isSheaf P h := by
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u})
    exact GrothendieckTopology.HasSheafCompose.isSheaf (F := forget (ModuleCat.{u} R)) P h

abbrev drop (X : Scheme.{u}) := sheafCompose X.smallEtaleTopology (underlying R)
instance : (drop R X).Additive where
  map_add := by intros; rfl

abbrev forgetD (X : Scheme.{u}) := derive (drop R X)

variable {X Y : Scheme.{u}} (c : continuousChange.{u}) (f : X ⟶ Y)

abbrev afterPush := comparison (F := direct (ModuleCat.{u} R) c f)
  (G := drop R Y) (H := drop R X ⋙ direct AddCommGrpCat.{u} c f) (Iso.refl _)

abbrev beforePush := comparison (F := drop R X)
  (G := direct AddCommGrpCat.{u} c f) (Iso.refl _)

abbrev afterSections (X : Scheme.{u}) := comparison (F := sections (ModuleCat.{u} R) X)
  (G := underlying R) (H := drop R X ⋙ sections AddCommGrpCat.{u} X) (Iso.refl _)

abbrev beforeSections (X : Scheme.{u}) := comparison (F := drop R X)
  (G := sections AddCommGrpCat.{u} X) (Iso.refl _)

end GeoVolumeTwo.Etale.Coefficients

namespace Specs.GeoVolumeTwo.EtaForget
open _root_.GeoVolumeTwo.Etale.Coefficients

def acyclic : Prop := ∀ (R : Type u) [CommRing R] (X : Scheme.{u})
    (F : ModSheaf X R) [Injective F] (U : X.Etale) (n : ℕ), 0 < n →
    IsZero (((classes AddCommGrpCat.{u} X n).obj ((drop R X).obj F)).obj (op U))

def exactForget : Prop := ∀ (R : Type u) [CommRing R],
  IsIso (underlying R).rightDerivedFunctorPlusUnit ∧
  ∀ X : Scheme.{u}, IsIso (drop R X).rightDerivedFunctorPlusUnit

def global : Prop := ∀ (R : Type u) [CommRing R] (X : Scheme.{u}),
  IsIso (afterSections R X) ∧ IsIso (beforeSections R X)

def images : Prop := ∀ (R : Type u) [CommRing R] (c : continuousChange.{u})
    {X Y : Scheme.{u}} (f : X ⟶ Y),
  IsIso (afterPush R c f) ∧ IsIso (beforePush R c f)

def squares : Prop := ∀ (R : Type u) [CommRing R] (c : continuousChange.{u})
    (m : System (ModuleCat.{u} R) c) (a : System AddCommGrpCat.{u} c),
  ∃ e : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
      push (ModuleCat.{u} R) c f ⋙ forgetD R Y ≅ forgetD R X ⋙ push AddCommGrpCat.{u} c f,
  (∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    afterPush R c f ≫ (e f).hom = beforePush R c f) ∧
  ∃ l : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
      forgetD R Y ⋙ a.pull f ≅ m.pull f ⋙ forgetD R X,
  (∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    (l f).hom = (mateEquiv (m.derivedAdj f) (a.derivedAdj f)).symm (e f).hom) ∧
  ∀ {W X Y Z : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : p ≫ f = q ≫ g)
    (K : DerivedCategory.Plus (ModSheaf X R)),
    (l g).hom.app ((push (ModuleCat.{u} R) c f).obj K) ≫
      (forgetD R Y).map ((m.bc w).app K) ≫ (e q).hom.app ((m.pull p).obj K) =
    (a.pull g).map ((e f).hom.app K) ≫ (a.bc w).app ((forgetD R X).obj K) ≫
      (push AddCommGrpCat.{u} c q).map ((l p).hom.app K)
end Specs.GeoVolumeTwo.EtaForget
