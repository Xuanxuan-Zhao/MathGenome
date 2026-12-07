import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveTwistCohomology
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjHomogeneousQuotients
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveDehomogenization
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence

open RelativeProjectiveSpace (grading affineProj)
open ProjectiveTwistCohomology (ProjectiveComparison)
open ProjectiveTwistSheaves (Model modelTwist chart signedFrame frameOne)
open ProjHomogeneousQuotients (quotientPiece quotientMapValue localizedIdeal)
open ProjectiveDehomogenization (dehomogenizedIdeal dehomogenize ratios)
open _root_.SchemeFoundations.LineBundleSpecs (unit homToSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {d : ℕ}

abbrev Equation (k : Type u) [Field k] (d : ℕ) := grading k 2 d
abbrev PlaneIdeal (k : Type u) [Field k] := HomogeneousIdeal (grading k 2)

abbrev fixedChart (k : Type u) [Field k] (i : Fin 3) :=
  Proj.basicOpen (grading k 2) (MvPolynomial.X i)

def chartEquation (F : Equation k d) (i : Fin 3) :
    Γ(Proj (grading k 2), fixedChart k i) :=
  Proj.awayToSection (grading k 2) (MvPolynomial.X i)
    (ratios k i (dehomogenize k i F.val))

def DehomogenizedPlaneIdealStatement : Prop :=
  ∀ {k : Type u} [Field k] {d : ℕ} (F : Equation k d) (I : PlaneIdeal k),
    I.toIdeal = Ideal.span {F.val} → ∀ i : Fin 3,
      dehomogenizedIdeal k i I.toIdeal = Ideal.span {dehomogenize k i F.val}

def PlaneChartIdealStatement : Prop :=
  ∀ {k : Type u} [Field k] {d : ℕ} (F : Equation k d) (I : PlaneIdeal k),
    I.toIdeal = Ideal.span {F.val} → ∀ i : Fin 3,
      localizedIdeal I (MvPolynomial.X i) = Ideal.span {ratios k i (dehomogenize k i F.val)}

def PlaneChartFractionStatement : Prop :=
  ∀ {k : Type u} [Field k] {d : ℕ} (F : Equation k d) (i : Fin 3),
    ratios k i (dehomogenize k i F.val) =
      HomogeneousLocalization.Away.mk (grading k 2)
        (MvPolynomial.isHomogeneous_X k i) d F.val (by simp)

def PlaneChartNonzeroStatement : Prop :=
  ∀ {k : Type u} [Field k] {d : ℕ} (F : Equation k d), F.val ≠ 0 →
    ∀ i : Fin 3, ratios k i (dehomogenize k i F.val) ≠ 0

def PlaneChartKernelStatement : Prop :=
  ∀ {k : Type u} [Field k] {d : ℕ} (F : Equation k d) (I : PlaneIdeal k),
    I.toIdeal = Ideal.span {F.val} → ∀ i : Fin 3,
      RingHom.ker ((quotientMapValue I).app (fixedChart k i)).hom = Ideal.span {chartEquation F i}

def PlaneEffectiveCartierStatement : Prop :=
  ∀ {k : Type u} [Field k] {d : ℕ} (F : Equation k d), F.val ≠ 0 →
    ∀ (I : PlaneIdeal k), I.toIdeal = Ideal.span {F.val} →
      ∀ x : Proj (grading k 2), ∃ (U : (Proj (grading k 2)).affineOpens)
        (_ : x ∈ U.1) (r : Γ(Proj (grading k 2), U.1)),
          r ∈ nonZeroDivisors _ ∧ (quotientMapValue I).ker.ideal U = Ideal.span {r}

def immersion (I : PlaneIdeal k) (M : ProjectiveComparison (.of k) 2) :
    Proj (quotientPiece I) ⟶ (Model M.p).left :=
  quotientMapValue I ≫ M.C.compare.hom

def restrictionMap (I : PlaneIdeal k) (M : ProjectiveComparison (.of k) 2) :
    unit (Model M.p).left ⟶
      (Scheme.Modules.pushforward (immersion I M)).obj (unit (Proj (quotientPiece I))) :=
  SheafOfModules.unitToPushforwardObjUnit (immersion I M).toRingCatSheafHom

def ImmersionOverBaseStatement : Prop :=
  ∀ {k : Type u} [Field k] (I : PlaneIdeal k) (M : ProjectiveComparison (.of k) 2),
    immersion I M ≫ (Model M.p).hom =
      quotientMapValue I ≫ (affineProj (.of k) 2).hom

theorem chart_preimage (M : ProjectiveComparison (.of k) 2) (i : Fin 3) :
    M.C.compare.hom ⁻¹ᵁ chart M.G {i} = fixedChart k i := by
  rw [M.C.preimage]
  simp [fixedChart, LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness.standardOpen,
    LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness.chartProduct]

def TwistSequenceStatement : Prop :=
  ∀ {k : Type u} [Field k] {d : ℕ} (F : Equation k d), F.val ≠ 0 →
    ∀ (I : PlaneIdeal k), I.toIdeal = Ideal.span {F.val} →
      ∀ (M : ProjectiveComparison (.of k) 2),
        ∃ (f : modelTwist M.p (-(d : ℤ)) ⟶ unit (Model M.p).left)
          (w : f ≫ restrictionMap I M = 0),
          (ShortComplex.mk f (restrictionMap I M) w).ShortExact ∧
          ∀ i : Fin 3, M.C.compare.hom.appLE _ _ (chart_preimage M i).ge
            (f.app (chart M.G {i})
              (signedFrame (frameOne M.D i)
                ((homToSheaf _ _).app (op (chart M.G {i})) (M.T.dualMap i)) (-(d : ℤ)))) =
            chartEquation F i

end Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence
