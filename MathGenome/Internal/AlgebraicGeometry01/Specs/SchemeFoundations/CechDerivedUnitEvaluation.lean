import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CechEvaluationComposition
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.CechToCohomology
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

noncomputable section
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.OrderedCechSource
open Specs.SchemeFoundations.OrderedCechRoofComparison
open Specs.SchemeFoundations.CechEvaluationComposition
open _root_.SchemeFoundations.LineBundleSpecs
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.CechDerivedUnitEvaluation

attribute [local instance] HasDerivedCategory.standard

variable {A : CommRingCat.{u}} {X : Scheme.{u}}

abbrev S (p : X ⟶ Spec A) := sectionsFunctor (Over.mk p)

abbrev sectionsOver (p : X ⟶ Spec A) :
    DerivedCategory.Plus X.Modules ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (S p).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι

abbrev derivedSheafSections (p : X ⟶ Spec A) :=
  DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙ sectionsOver p

abbrev HScalar (A : CommRingCat.{u}) (a : ℤ) :=
  DerivedCategory.homologyFunctor (ModuleCat.{u} A) a

abbrev scalarStalk (A : CommRingCat.{u}) :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)

def sheafCohomologyComparison (p : X ⟶ Spec A) (a : ℕ) :
    derivedSheafSections p ⋙ HScalar A (a : ℤ) ≅ baseCohomologyValue p ⊤ a :=
  natRightDerivedIso (S p) a ≪≫ sectionCohomologyIso p a

/-- The ordinary map from the base ring to global sections induced by the section 1. -/
def scalarSection (p : X ⟶ Spec A) : ModuleCat.of A A ⟶ (S p).obj (unit X) :=
  ModuleCat.ofHom (Y := (S p).obj (unit X)) ((LinearMap.id : A →ₗ[A] A).smulRight (show (S p).obj (unit X) from (1 : Γ(X, ⊤))))

/-- Place the global unit in degree zero and follow it by the derived-functor unit. -/
def scalarUnit (p : X ⟶ Spec A) :
    scalarStalk A ⟶ (derivedSheafSections p).obj (unit X) :=
  (DerivedCategory.singleFunctor _ 0).map (scalarSection p) ≫
    DerivedCategory.Plus.ι.map ((unitOnStalk (S p)).app (unit X))

/-- Lift from the full derived category to its full bounded-below subcategory. -/
def liftClass {M N : X.Modules} {a : ℤ}
    (x : ShiftedHom (inDerived M) (inDerived N) a) :
    ShiftedHom ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M)
      ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj N) a :=
  DerivedCategory.Plus.ι.preimage
    (x ≫ (DerivedCategory.Plus.ι.commShiftIso a).inv.app
      ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj N))

def sectionClass (p : X ⟶ Spec A) {M N : X.Modules} {a : ℤ}
    (x : ShiftedHom (inDerived M) (inDerived N) a) :
    ShiftedHom ((derivedSheafSections p).obj M) ((derivedSheafSections p).obj N) a :=
  ShiftedHom.map (liftClass x) (sectionsOver p)

def scalarOne (A : CommRingCat.{u}) : (HScalar A 0).obj (scalarStalk A) :=
  (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).inv.app
    (ModuleCat.of A A) (1 : A)

/-- Evaluate the image of a shifted class on the canonical unit in degree zero. -/
def evaluate (p : X ⟶ Spec A) {F : X.Modules} {a : ℤ}
    (x : ShiftedHom (inDerived (unit X)) (inDerived F) a) :
    (HScalar A a).obj ((derivedSheafSections p).obj F) :=
  ((HScalar A 0).shiftMap (sectionClass p x) 0 a (add_zero a))
    ((HScalar A 0).map (scalarUnit p) (scalarOne A))

def sheafCohomologyComparisonType :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) (a : ℕ),
    derivedSheafSections p ⋙ HScalar A (a : ℤ) ≅ baseCohomologyValue p ⊤ a

def scalarUnitType :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A),
    scalarStalk A ⟶ (derivedSheafSections p).obj (unit X)

def sectionClassType :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    {M N : X.Modules} {a : ℤ},
    ShiftedHom (inDerived M) (inDerived N) a →
      ShiftedHom ((derivedSheafSections p).obj M) ((derivedSheafSections p).obj N) a

def evaluateType :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) {F : X.Modules} {a : ℤ},
    ShiftedHom (inDerived (unit X)) (inDerived F) a →
      (HScalar A a).obj ((derivedSheafSections p).obj F)

def sectionsOver_eqType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A),
    sectionsOver p = derivedBaseSectionsValue p ⊤ ⋙ DerivedCategory.Plus.ι

def liftClass_mapType : Prop :=
  ∀ {X : Scheme.{u}} {M N : X.Modules} {a : ℤ} (x : ShiftedHom (inDerived M) (inDerived N) a),
    ShiftedHom.map (liftClass x) DerivedCategory.Plus.ι = x

def scalarUnit_degreeZeroType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A),
    (S p).rightDerivedZeroIsoSelf.hom.app (unit X)
      ((sectionCohomologyIso p 0).inv.app (unit X)
        ((sheafCohomologyComparison p 0).hom.app (unit X)
          ((HScalar A 0).map (scalarUnit p) (scalarOne A)))) = (1 : Γ(X, ⊤))

/-- The assertion applies to the very same normalized class maps used in cup evaluation. -/
def evaluateCanonicalType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} {J : Type u} [LinearOrder J]
    (p : X ⟶ Spec A) (U : J → X.Opens) {F : X.Modules}
    (I : InjectiveResolution F)
    (L : ∀ N : X.Modules, LocalCoefficients (unit X) N N)
    (e : ∀ n : ℕ, H p F n ≅ (Cech p U F).homology n)
    (c : ∀ n : ℕ, (Cech p U F).homology n ≃+
      (inDerived (unit X) ⟶ (inDerived F)⟦(n : ℤ)⟧)),
    (∀ N, IsUnitCoefficients (L N)) →
    IsCanonicalComparison p U I I (fun n ↦ L (I.cocomplex.X n)) e c →
    ∀ (n : ℕ) (z : H p F n),
      (sheafCohomologyComparison p n).hom.app F (evaluate p (c n ((e n).hom z))) = z

def evaluatePairingType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} {J : Type u} [LinearOrder J]
    {p : X ⟶ Spec A} {U : J → X.Opens}
    {e : CohomologyComparison p U} {E W : X.Modules} {hW : W.IsQuasicoherent}
    (P : EvaluationPairing p U e E W hW) (n : ℕ),
    (∀ x : H p E n,
      (sheafCohomologyComparison p n).hom.app E
        (evaluate p (P.alpha n ((e E P.hE n).hom x))) = x) ∧
    (∀ z : H p W n,
      (sheafCohomologyComparison p n).hom.app W
        (evaluate p (P.gamma n ((e W hW n).hom z))) = z)

def evaluate_naturalType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) {F G : X.Modules} (g : F ⟶ G) (n : ℕ)
    (x : ShiftedHom (inDerived (unit X)) (inDerived F) (n : ℤ)),
    (sheafCohomologyComparison p n).hom.app G
      (evaluate p (x ≫ (shiftFunctor _ (n : ℤ)).map
        (DerivedCategory.Q.map ((CochainComplex.singleFunctor X.Modules 0).map g)))) =
    (baseCohomologyValue p ⊤ n).map g
      ((sheafCohomologyComparison p n).hom.app F (evaluate p x))

end Specs.SchemeFoundations.CechDerivedUnitEvaluation
