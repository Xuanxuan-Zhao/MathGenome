import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SchemeFiberProducts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SchemeFibers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
noncomputable section

namespace GeoVolumeTwo.Base

abbrev SchemeOverRing := @GeoVolumeTwo.SchemeOverRing.{u}
abbrev FieldPoint := @GeoVolumeTwo.FieldPoint.{u}
abbrev GeometricPoint := @GeoVolumeTwo.GeometricPoint.{u}
abbrev schemeDimension := GeoVolumeTwo.schemeDimension.{u}
abbrev ringDimension := GeoVolumeTwo.ringDimension.{u}
abbrev residueField := GeoVolumeTwo.residueField.{u}
abbrev baseChange := @GeoVolumeTwo.baseChange.{u}
abbrev projection {S T : Scheme.{u}} (X : Over S) (g : T ⟶ S) :=
  SchemeFoundations.SchemeFiberProducts.fst X.hom g
abbrev structureMap {S T : Scheme.{u}} (X : Over S) (g : T ⟶ S) :=
  SchemeFoundations.SchemeFiberProducts.snd X.hom g
abbrev fiber := @GeoVolumeTwo.fiber.{u}
abbrev baseChangeId := GeoVolumeTwo.baseChangeId.{u}
abbrev baseChangeComp := @GeoVolumeTwo.baseChangeComp.{u}
abbrev restrictIso := @GeoVolumeTwo.restrictIso.{u}

theorem baseChangeSquare {S T : Scheme.{u}} (X : Over S) (g : T ⟶ S) :
    IsPullback (projection X g) (structureMap X g) X.hom g :=
  IsPullback.of_hasPullback X.hom g

theorem projectionNatural {S T : Scheme.{u}} {X Y : Over S} (a : X ⟶ Y) (g : T ⟶ S) :
    ((baseChange g).map a).left ≫ projection Y g = projection X g ≫ a.left := by
  exact pullback.lift_fst _ _ _

theorem restrictProjections {S : Scheme.{u}} (X : Over S) (W : S.Opens) :
    (restrictIso X W).hom ≫ (X.hom ⁻¹ᵁ W).ι = projection X W.ι ∧
    (restrictIso X W).hom ≫ (X.hom ∣_ W) = structureMap X W.ι :=
  ⟨pullbackRestrictIsoRestrict_hom_ι X.hom W,
    pullbackRestrictIsoRestrict_hom_morphismRestrict X.hom W⟩

theorem fiberSquare {S : Scheme.{u}} (X : Over S) (s : S) :
    IsPullback (projection X (S.fromSpecResidueField s)) (fiber X s).hom
      X.hom (S.fromSpecResidueField s) :=
  SchemeFoundations.SchemeFibers.fiber_isPullback X.hom s

end GeoVolumeTwo.Base
