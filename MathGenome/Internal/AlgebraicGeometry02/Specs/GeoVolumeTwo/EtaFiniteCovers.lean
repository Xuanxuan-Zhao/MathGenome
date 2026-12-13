import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLocSys
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFiniteCovers

abbrev Cover (X : Scheme.{u}) := (finiteObjects X).FullSubcategory

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point X Ω)

abbrev lifts : Cover X ⥤ Type u :=
  (finiteObjects X).ι ⋙ (Scheme.pointSmallEtale s).fiber

def fiber (h : ∀ Y, Finite ((lifts s).obj Y)) : Cover X ⥤ FintypeCat.{u} where
  obj Y := @FintypeCat.of _ (h Y)
  map f := FintypeCat.homMk ((lifts s).map f)
  map_id Y := by ext x; exact ConcreteCategory.congr_hom ((lifts s).map_id Y) x
  map_comp f g := by ext x; exact ConcreteCategory.congr_hom ((lifts s).map_comp f g) x

end GeoVolumeTwo.EtaFiniteCovers

namespace Specs.GeoVolumeTwo.EtaFiniteCovers
open _root_.GeoVolumeTwo.EtaFiniteCovers

def finite : Prop := ∀ {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Point X Ω) (Y : Cover X), Finite ((lifts s).obj Y)

def small : Prop := ∀ (X : Scheme.{u}) [ConnectedSpace X] [IsLocallyNoetherian X],
  EssentiallySmall.{u} (Cover X)

def maps : Prop := ∀ {X : Scheme.{u}} {Y Z : Cover X} (f g : Y ⟶ Z),
  IsFinite f.hom.left ∧ Etale f.hom.left ∧
  IsOpenImmersion (equalizer.ι f.hom.left g.hom.left) ∧
  IsClosedImmersion (equalizer.ι f.hom.left g.hom.left)

def components : Prop := ∀ {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]
    (Y : Cover X), Finite (ConnectedComponents Y.obj.left) ∧
    ∀ y : Y.obj.left, ∃ U : Y.obj.left.Opens, (U : Set Y.obj.left) = connectedComponent y ∧
      IsClosedImmersion U.ι ∧ ConnectedSpace U ∧ IsFinite (U.ι ≫ Y.obj.hom) ∧
        Etale (U.ι ≫ Y.obj.hom) ∧ Surjective (U.ι ≫ Y.obj.hom)

def reflects : Prop := ∀ {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point X Ω)
    (h : ∀ Y, Finite ((lifts s).obj Y)), (fiber s h).ReflectsIsomorphisms
end Specs.GeoVolumeTwo.EtaFiniteCovers
