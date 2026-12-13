import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaImages
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.CategoryTheory.Sites.Subcanonical

open AlgebraicGeometry CategoryTheory Limits
universe u
noncomputable section

namespace GeoVolumeTwo.Etale
def finiteObjects (X : Scheme.{u}) : ObjectProperty X.Etale :=
  fun U => IsFinite U.hom
end GeoVolumeTwo.Etale

namespace Specs.GeoVolumeTwo.EtaLocSys
open _root_.GeoVolumeTwo.Etale
set_option maxHeartbeats 800000

def subcanonical : Prop := ∀ X : Scheme.{u}, X.smallEtaleTopology.Subcanonical

def maps : Prop := ∀ (X : Scheme.{u}) [X.smallEtaleTopology.Subcanonical],
  ((finiteObjects X).ι ⋙ X.smallEtaleTopology.yoneda).Full ∧
  ((finiteObjects X).ι ⋙ X.smallEtaleTopology.yoneda).Faithful

def classification : Prop := ∀ (X : Scheme.{u}) [X.smallEtaleTopology.Subcanonical]
    (F : SetSheaf X), finiteLocallyConstantSet F ↔
      ((finiteObjects X).ι ⋙ X.smallEtaleTopology.yoneda).essImage F

def fibres : Prop := ∀ (X : Scheme.{u}) [X.smallEtaleTopology.Subcanonical]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω),
  Nonempty (X.smallEtaleTopology.yoneda ⋙ stalkSet s ≅ (Scheme.pointSmallEtale s).fiber)

def pullbacks : Prop := ∀ {X Y : Scheme.{u}} [X.smallEtaleTopology.Subcanonical]
    [Y.smallEtaleTopology.Subcanonical] (f : X ⟶ Y),
  (∀ U : Y.Etale, finiteObjects Y U → finiteObjects X ((change f).obj U)) ∧
  Nonempty (Y.smallEtaleTopology.yoneda ⋙ inverseImage (Type u) f ≅
    change f ⋙ X.smallEtaleTopology.yoneda)

def limits : Prop := ∀ (X : Scheme.{u}) [X.smallEtaleTopology.Subcanonical],
  HasFiniteLimits (finiteObjects X).FullSubcategory ∧
  PreservesFiniteLimits ((finiteObjects X).ι ⋙ Scheme.Etale.forget X) ∧
  PreservesFiniteLimits ((finiteObjects X).ι ⋙ X.smallEtaleTopology.yoneda)
end Specs.GeoVolumeTwo.EtaLocSys
