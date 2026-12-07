import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SeparatedCohomologyLocalization
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HigherImageBaseChangeMap
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.HigherDirectImageLocalDescription

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
open LinearAlgebraicGroups.Specs.OrderedCechComparison (cohomology IsCohomologyMap)
open Specs.SchemeFoundations.SeparatedCohomologyLocalization (basePresheaf localCohomology)
open Specs.SchemeFoundations.DerivedSchemeSections (higherDirectImageValue localCohomologyValue)
open Specs.SchemeFoundations.HigherImageBaseChangeMap (Model modelIso sectionClassMap)
open SchemeFoundations.DerivedSchemeSections (sections sheafify)
open AdvancedHomologicalAlgebra.HigherDirectImageLocalDescription (sheafifyHomologyIso)
open scoped AlgebraicGeometry

set_option maxHeartbeats 350000

universe u

noncomputable section

namespace Specs.SchemeFoundations.FlatPrincipalRestriction

/-- The prescribed native cohomology comparison for the localization at one element. -/
abbrev AwayBaseChange {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (F : X.Modules) (s : A) : Prop :=
  CohomologyBaseChange (algebraMap A (Localization.Away s)) (Over.mk p) F

/-- The actual restriction maps on the presheaf, with all scalars restricted to the base. -/
abbrev PrincipalRestrictions {A : CommRingCat.{u}} (P : (Spec A).PresheafOfModules) :
    Prop :=
  ∀ s : A, IsLocalizedModule.Away s
    ((basePresheaf P).map (PrimeSpectrum.basicOpen s).leTop.op).hom

/-- The normalized adjoint of native base change fits into the diagram of
the actual restriction, with its original base-ring action. -/
def principalRestrictionComparisonType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (F : X.Modules) (s : A) (q : ℕ),
    let φ : A →+* Localization.Away s := algebraMap A (Localization.Away s)
    let Z := Over.mk p
    let B := (changeBase φ).obj Z
    let F' := fibreSheaf φ Z F
    let H : ModuleCat.{u} A := (cohomology Z q).obj F
    let H' : ModuleCat.{u} (Localization.Away s) := (cohomology B q).obj F'
    let R := ModuleCat.restrictScalars.{u} φ
    let D : (Spec A).Opens := PrimeSpectrum.basicOpen s
    let P := basePresheaf (localCohomology p F q)
    let r : P.obj (op ⊤) ⟶ P.obj (op D) := P.map D.leTop.op
    ∀ (e : (ModuleCat.extendScalars.{u,u,u} φ).obj H ≅ H'),
      let m : H ⟶ R.obj H' := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv H H' e.hom
      IsCohomologyMap (X := Z) (Y := B) φ (fibreProjection φ Z) (fibreProjection_over φ Z)
        (fibreCoefficientMap φ Z F) q m →
      ∃ (c : P.obj (op ⊤) ≅ H) (d : P.obj (op D) ≅ R.obj H'),
        r ≫ d.hom = c.hom ≫ m

def principalRestrictionLocalizesType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    [QuasiCompact p] [QuasiSeparated p] (F : X.Modules), F.IsQuasicoherent →
    ∀ (s : A), AwayBaseChange p F s → ∀ q : ℕ,
      IsLocalizedModule.Away s ((basePresheaf (localCohomology p F q)).map
        (PrimeSpectrum.basicOpen s).leTop.op).hom

/-- The unit here is the unit of module sheafification over the actual ring sheaf. -/
abbrev sheafificationUnit {S : Scheme.{u}} (P : S.PresheafOfModules) :=
  (PresheafOfModules.sheafificationAdjunction.{u} (R := S.ringCatSheaf)
    (𝟙 S.ringCatSheaf.obj)).unit.app P

def sheafificationOfPrincipalLocalizationType : Prop :=
  ∀ {A : CommRingCat.{u}} (P : (Spec A).PresheafOfModules),
    PrincipalRestrictions P →
    ((sheafify (Spec A)).obj P).IsQuasicoherent ∧
      ∀ s : A, IsIso ((sheafificationUnit P).app (op (PrimeSpectrum.basicOpen s)))

def higherImageQuasicoherentOfPrincipalLocalizationType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) (F : X.Modules) (q : ℕ),
    PrincipalRestrictions (localCohomology p F q) →
    ((higherDirectImageValue p q).obj F).IsQuasicoherent

/-- Evaluation of the presheaf computed on the prescribed injective model.
Presheaf evaluation is exact. -/
def classSourceIso {X S : Scheme.{u}} (p : X ⟶ S) (U : S.Opens)
    {F : X.Modules} (I : Model F) (q : ℕ) :
    (localCohomologyValue p q |>.obj F).obj (op U) ≅
      ((sections U).mapHomologicalComplex (.up ℤ) |>.obj
        ((Scheme.Modules.pushforward p).mapHomologicalComplex (.up ℤ) |>.obj
          I.complex.obj)).homology (q : ℤ) := by
  let C := Scheme.Modules.pushforward p ⋙ Scheme.Modules.toPresheafOfModules S
  let E := PresheafOfModules.evaluation.{u} S.ringCatSheaf.obj (op U)
  exact E.mapIso (modelIso C I q) ≪≫
    ((((C.mapHomologicalComplex (.up ℤ)).obj I.complex.obj).sc (q : ℤ)).mapHomologyIso E).symm

/-- The exact sheafification comparison on the same injective model. -/
def classTargetIso {X S : Scheme.{u}} (p : X ⟶ S)
    {F : X.Modules} (I : Model F) (q : ℕ) :
    (sheafify S).obj ((localCohomologyValue p q).obj F) ≅
      ((Scheme.Modules.pushforward p).mapHomologicalComplex (.up ℤ) |>.obj
        I.complex.obj).homology (q : ℤ) := by
  let C := Scheme.Modules.pushforward p ⋙ Scheme.Modules.toPresheafOfModules S
  let K := ((Scheme.Modules.pushforward p).mapHomologicalComplex (.up ℤ)).obj I.complex.obj
  exact (sheafify S).mapIso (modelIso C I q) ≪≫
    sheafifyHomologyIso S.ringCatSheaf K (q : ℤ)

def sectionClassNormalizationType : Prop :=
  ∀ {X S : Scheme.{u}} (p : X ⟶ S) (U : S.Opens)
    (F : X.Modules) (I : Model F) (q : ℕ),
    let K := ((Scheme.Modules.pushforward p).mapHomologicalComplex (.up ℤ)).obj I.complex.obj
    (classSourceIso p U I q).hom ≫ sectionClassMap U K q =
      (sheafificationUnit ((localCohomologyValue p q).obj F)).app (op U) ≫
        (sections U).map (classTargetIso p I q).hom

def sectionClassIsoOfPrincipalLocalizationType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (F : X.Modules) (q : ℕ),
    PrincipalRestrictions (localCohomology p F q) →
    ∀ I : Model F, IsIso (sectionClassMap ⊤
      (((Scheme.Modules.pushforward p).mapHomologicalComplex (.up ℤ)).obj I.complex.obj) q)

/-- The two consequences on an affine base, with the prescribed native
comparison only for the principal localizations of that base. -/
def higherImageAndSectionClassOfAwayBaseChangeType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    [QuasiCompact p] [QuasiSeparated p] (F : X.Modules), F.IsQuasicoherent →
    (∀ s : A, AwayBaseChange p F s) → ∀ q : ℕ,
    ((higherDirectImageValue p q).obj F).IsQuasicoherent ∧
      ∀ I : Model F, IsIso (sectionClassMap ⊤
        (((Scheme.Modules.pushforward p).mapHomologicalComplex (.up ℤ)).obj I.complex.obj) q)

end Specs.SchemeFoundations.FlatPrincipalRestriction
