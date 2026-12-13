import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSlice

open CategoryTheory AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice DerivedCategory.Plus
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.EtaPullRestriction

abbrev toIdentity {X : Scheme.{u}} (V : X.Etale) : V ⟶ identityObject X :=
  MorphismProperty.Over.homMk V.hom (Category.comp_id _) trivial

def restrict {X : Scheme.{u}} (V : X.Etale) :
    Derived.sections AddCommGrpCat.{u} X ⟶ inclusion AddCommGrpCat.{u} X ⋙ atObject AddCommGrpCat.{u} V where
  app F := F.obj.map (toIdentity V).op
  naturality _ _ t := (t.hom.naturality (toIdentity V).op).symm
end GeoVolumeTwo.EtaPullRestriction

namespace Specs.GeoVolumeTwo.EtaPullRestriction

def restriction : Prop :=
  ∀ (c : continuousChange.{u}) (s : Derived.System AddCommGrpCat.{u} c) {X : Scheme.{u}} (V : X.Etale)
    (hf : IsIso (comparison (sectionsIso AddCommGrpCat.{u} c V.hom))) (F : AbSheaf X) (N : AbSheaf V.left)
    (a : (inverseImage AddCommGrpCat.{u} V.hom).obj F ⟶ N) [IsIso a] (n : ℕ),
    ∃ e : (higher (inclusion AddCommGrpCat.{u} X ⋙ atObject AddCommGrpCat.{u} V) n).obj F ≅ (H AddCommGrpCat.{u} V.left n).obj N,
      (homologyFunctor AddCommGrpCat.{u} n).map
        ((_root_.GeoVolumeTwo.EtaPullRestriction.restrict V).rightDerivedFunctorPlus.app
          ((singleFunctor _ 0).obj F)) ≫ e.hom = pullCohomology s V.hom hf a n
end Specs.GeoVolumeTwo.EtaPullRestriction
