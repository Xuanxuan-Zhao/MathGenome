import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveTwistCohomology
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowFirstChernAction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness
open LinearAlgebraicGroups.Specs.FlagCohomology (groundRingHomOpen)
open SchemeFoundations.LineBundleSpecs SchemeFoundations.DivisorSpecs
open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.ProjTwistingLine (chartRatio restrictModule restrictRing)
open Specs.SchemeFoundations.ChowFirstChernAction
open scoped AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

universe u

namespace Specs.SchemeFoundations.ProjectiveLineTwistSectionProducts

/-- Include the nonnegative exponents of a polynomial among the integral Laurent exponents. -/
def integralExponents : (Fin 2 →₀ ℕ) →+ (Fin 2 → ℤ) where
  toFun a i := a i
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp

def polynomialToLaurent (A : CommRingCat.{u}) :
    MvPolynomial (Fin 2) A →+* LaurentPolynomial A (Fin 2) :=
  AddMonoidAlgebra.mapDomainRingHom A integralExponents

variable {A : CommRingCat.{u}} (M : ProjectiveComparison A 1)

abbrev Homogeneous (d : ℕ) := MvPolynomial.homogeneousSubmodule (Fin 2) A d

/-- The product in the signed model, with the degree identified with the natural-number sum. -/
def sectionProduct {d e : ℕ} (x : GlobalSections M.p (d : ℤ))
    (y : GlobalSections M.p (e : ℤ)) : GlobalSections M.p (d + e : ℕ) :=
  (eqToHom (congrArg (modelTwist M.p) (Int.natCast_add d e).symm)).app ⊤
    ((M.T.mulIso (d : ℤ) (e : ℤ)).hom.app ⊤ (tensorSection _ _ ⊤ x y))

def coordinateRatioOn (i j : Fin 2) : Γ(P M.p, chart M.G {i}) :=
  restrictRing (singleton_chart M.G i).le
    (chartRatio M.G (topAffine A) (coord M.p i) (coord M.p j))

/-- One simultaneous choice of section comparisons, normalized on the actual charts. -/
structure SectionComparison where
  homogeneous (d : ℕ) : GlobalSections M.p (d : ℤ) ≃ₗ[A] Homogeneous (A := A) d
  laurent (d : ℤ) : GlobalSections M.p d ≃ₗ[A] (Lower 1 d →₀ A)
  monomial_restrict (d : ℤ) {s : Finset (Fin 2)} (hs : s.Nonempty) (a : Lower 1 d) (c : A) :
    ((M.T.sections d hs).toLinearMap
      (restrictModule le_top ((laurent d).symm (Finsupp.single a c)))).val =
      (AddMonoidAlgebra.single a.val.val c : LaurentPolynomial A (Fin 2))
  chart_formula (d : ℕ) {s : Finset (Fin 2)} (hs : s.Nonempty) (x : GlobalSections M.p (d : ℤ)) :
    ((M.T.sections d hs).toLinearMap (restrictModule le_top x)).val =
      polynomialToLaurent A ((homogeneous d x).val)
  multiply {d e : ℕ} (x : GlobalSections M.p (d : ℤ)) (y : GlobalSections M.p (e : ℤ)) :
    (homogeneous (d + e) (sectionProduct M x y)).val =
      (homogeneous d x).val * (homogeneous e y).val
  scalar (a : A) :
    (homogeneous 0 (groundRingHomOpen (Model M.p) ⊤ a)).val = MvPolynomial.C a

def coordinateSection (S : SectionComparison M) (j : Fin 2) : Section (modelTwist M.p 1) ⊤ :=
  (S.homogeneous 1).symm ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X _ _⟩

def sectionsType : Prop :=
  ∀ (A : CommRingCat.{u}), ∃ M : ProjectiveComparison A 1, Nonempty (SectionComparison M)

def coordinateFormulaType : Prop :=
  ∀ {A : CommRingCat.{u}} (M : ProjectiveComparison A 1) (S : SectionComparison M),
    ∀ i j : Fin 2, restrictModule (V := chart M.G {i}) (M := modelTwist M.p 1) le_top (coordinateSection M S j) =
      coordinateRatioOn M i j • restrictModule (V := chart M.G {i}) (M := modelTwist M.p 1) le_top (coordinateSection M S i)

def coordinateFramesType : Prop :=
  ∀ {A : CommRingCat.{u}} (M : ProjectiveComparison A 1) (S : SectionComparison M),
    ∀ i : Fin 2, IsIso (sectionMap
      (restrictModule (M := modelTwist M.p 1) (V := chart M.G {i}) le_top (coordinateSection M S i)))

def vanishingType : Prop :=
  ∀ (A : CommRingCat.{u}) (d : ℤ), -1 ≤ d →
    IsZero ((baseCohomologyValue
      (Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace (Spec A) 1).hom ⊤ 1).obj
        (twist A 1 d))

/-- The divisor of the actual section corresponding to the first variable. -/
def coordinateDivisorType : Prop :=
  ∀ {k : Type u} [Field k] (M : ProjectiveComparison (CommRingCat.of k) 1)
    (S : SectionComparison M),
    ∃ (_ : IsIntegral (P M.p)) (_ : IsLocallyNoetherian (P M.p))
      (x : P M.p) (r : RationalSection (modelTwist M.p 1))
      (D : CartierDiv (P M.p)) (W : WeilDiv (P M.p)),
      x ∈ chart M.G ({1} : Finset (Fin 2)) ∧ x ∉ chart M.G ({0} : Finset (Fin 2)) ∧
      IsClosed ({x} : Set (P M.p)) ∧ (Model M.p).hom.residueDegree x = 1 ∧
      r.val = germ (M := modelTwist M.p 1) (U := ⊤) (genericPoint (P M.p)) (by trivial) (coordinateSection M S 0) ∧
      IsSectionDivisor r D ∧ IsDivisorCycle D W ∧
      ∀ y : P M.p, W.val y = if y = x then 1 else 0

end Specs.SchemeFoundations.ProjectiveLineTwistSectionProducts
