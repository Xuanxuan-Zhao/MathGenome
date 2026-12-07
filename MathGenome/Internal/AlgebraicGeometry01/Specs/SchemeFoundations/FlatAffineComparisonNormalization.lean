import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatAffineCochainBaseChange
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineModuleOperations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open LinearAlgebraicGroups.Specs.OrderedCechComparison (SchemeOverRing)
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
  (changeBase fibreProjection fibreSheaf CohomologyBaseChange)
open Specs.SchemeFoundations.DerivedSchemeSections (higherDirectImageValue)
open Specs.SchemeFoundations.HigherImageBaseChangeMap (sectionClassMap comparisonValueOnSquare)
open Specs.SchemeFoundations.FlatAffineCochainBaseChange (modelOfInjectiveResolution)

universe u
noncomputable section

namespace Specs.SchemeFoundations.FlatAffineComparisonNormalization

/-- The canonical affine pullback square used by global cohomology base change. -/
abbrev affineSquare {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (X : SchemeOverRing A) :
    IsPullback (fibreProjection φ X) ((changeBase φ).obj X).hom X.hom
      (Spec.map (CommRingCat.ofHom φ)) :=
  IsPullback.of_hasPullback X.hom (Spec.map (CommRingCat.ofHom φ))

/-- Affine comparison on the given injective models, with the terminal class
maps and the global cohomology calculation supplied by the preceding steps. -/
def comparisonIsIsoType : Prop :=
  ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B), φ.Flat →
    ∀ (X : SchemeOverRing A) [QuasiCompact X.hom] [QuasiSeparated X.hom]
      (F : X.left.Modules), F.IsQuasicoherent → CohomologyBaseChange φ X F →
    ∀ (q : ℕ) (I : InjectiveResolution F)
      (J : InjectiveResolution (fibreSheaf φ X F)),
    let Y := (changeBase φ).obj X
    let P := Scheme.Modules.pushforward X.hom
    let Q := Scheme.Modules.pushforward Y.hom
    ((higherDirectImageValue X.hom q).obj F).IsQuasicoherent →
    ((higherDirectImageValue Y.hom q).obj (fibreSheaf φ X F)).IsQuasicoherent →
    IsIso (sectionClassMap ⊤
      ((P.mapHomologicalComplex (.up ℤ)).obj (modelOfInjectiveResolution I).complex.obj) q) →
    IsIso (sectionClassMap ⊤
      ((Q.mapHomologicalComplex (.up ℤ)).obj (modelOfInjectiveResolution J).complex.obj) q) →
    IsIso (comparisonValueOnSquare (affineSquare φ X) q F)

end Specs.SchemeFoundations.FlatAffineComparisonNormalization
