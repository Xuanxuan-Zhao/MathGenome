import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZData
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineAcyclicity
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AcyclicPushforwardCohomology
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SeparatedCohomologyLocalization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations
open SchemeFoundations.DerivedSchemeSections (sections baseScalars inverseImageScalars)
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
universe u
noncomputable section

namespace Specs.GeoVolumeTwo.ZCoh
open _root_.GeoVolumeTwo

def degreeZero : Prop :=
  DerivedSchemeSections.degreeZeroType.{u} ∧
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) (U : X.Opens),
    ∃ e : baseCohomology p U 0 ≅ sections U ⋙ baseScalars p U,
      e.inv = Functor.whiskerRight (sections U).toRightDerivedZero (baseScalars p U)

def boundaries : Prop :=
  DerivedSchemeSections.cohomologyLongExactType.{u} ∧
  DerivedSchemeSections.forgetCoefficientsType.{u}

def scalarAction : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (U : X.Opens) (F : X.Modules) (a : A) (q : ℕ),
    (baseCohomology p U q).map (multiply (Over.mk p) a F) =
      a • 𝟙 ((baseCohomology p U q).obj F)

def localDescription : Prop :=
  DerivedSchemeSections.openComparisonType.{u} ∧
  DerivedSchemeSections.localEvaluationType.{u} ∧
  DerivedSchemeSections.localSheafificationType.{u}

def cech : Prop :=
  AffineCoverCohomology.affineIntersectionsType.{u} ∧
  AffineCoverCohomology.cechBoundedType.{u} ∧
  AffineCoverCohomology.affineCoverComparisonType.{u}

open SeparatedCohomologyLocalization in
def localization : Prop :=
  globalEvaluationType.{u} ∧ associatedHigherDirectImageType.{u} ∧
  principalLocalizationType.{u} ∧
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens),
    (⨆ i, U i) = ⊤ → AffineCoverCohomology.AffineIntersections U →
    ∀ (F : X.Modules), IsQuasicoherent F → ∀ (q : ℕ) (a : A),
      let P := basePresheaf (localCohomology p F q)
      IsLocalizedModule.Away a (P.map (PrimeSpectrum.basicOpen a).leTop.op).hom

def acyclicity : Prop :=
  AffineAcyclicity.affineAcyclicityType.{u} ∧
  AffineAcyclicity.affinePushforwardAcyclicityType.{u}

attribute [local instance] HasDerivedCategory.standard

def affineComparison : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] (U : Y.Opens),
    ∃ L : AdvancedHomologicalAlgebra.GrothendieckSpectralSequence.Package
        (Scheme.Modules.pushforward f) (sections U),
      ∀ (F : X.Modules), IsQuasicoherent F → ∀ q : ℕ,
        IsIso ((AcyclicPushforwardCohomology.rowEdgeValue f U L q).app F)

end Specs.GeoVolumeTwo.ZCoh
