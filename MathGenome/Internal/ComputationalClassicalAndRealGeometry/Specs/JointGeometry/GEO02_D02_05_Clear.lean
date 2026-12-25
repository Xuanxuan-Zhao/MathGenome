import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_05_Divisors
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_04_Charts

/-! Clearing the poles of a rationally supported divisor on a smooth plane curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry BigOperators

namespace Specs.JointGeometry.PlaneCurveClear

open PlaneCurve
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.ProjectiveDehomogenization (dehomogenize)

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Comparison := ProjectiveComparison (.of ℚ) 2

def baseScalars (C : Data ℚ) : ℚ →+* Γ(scheme C, ⊤) :=
  ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (structureMap C).appTop).hom

def fieldScalars (C : Data ℚ) [IsIntegral (scheme C)] : ℚ →+* functionField C :=
  letI : Nonempty (⊤ : (scheme C).Opens) := ⟨⟨genericPoint (scheme C), trivial⟩⟩
  ((scheme C).germToFunctionField ⊤).hom.comp (baseScalars C)

def globalCoefficient (C : Data ℚ) (M : Comparison) (m : ℤ) (i : Fin 3)
    (s : Γ(twist C M m, ⊤)) : Γ(scheme C, modelOpen C M i) :=
  chartCoefficient C M m i
    ((twist C M m).presheaf.map (homOfLE le_top : modelOpen C M i ⟶ ⊤).op s)

def genericCoefficient (C : Data ℚ) [IsIntegral (scheme C)] (M : Comparison)
    (m : ℤ) (i : Fin 3) [Nonempty (modelOpen C M i)]
    (s : Γ(twist C M m, ⊤)) : functionField C :=
  (scheme C).germToFunctionField _ (globalCoefficient C M m i s)

def positiveSupport (C : Data ℚ) (D : Divisor C) : Finset (ClosedPoint C) :=
  D.support.filter fun P => 0 < D P

def lineForm (a : Fin 3 → ℚ) : MvPolynomial (Fin 3) ℚ :=
  ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i

theorem modelOpen_eq (C : Data ℚ) (M : Comparison) (i : Fin 3) :
    modelOpen C M i = standardOpen C i := by
  change (inclusion C ≫ M.C.compare.hom) ⁻¹ᵁ _ = _
  rw [Scheme.Hom.comp_preimage,
    Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence.chart_preimage]
  rfl

/-- The section on the curve represented by a form, expressed in each signed chart frame. -/
def RepresentsForm (C : Data ℚ) (M : Comparison) (m : ℕ)
    (h : MvPolynomial (Fin 3) ℚ) (s : Γ(twist C M m, ⊤)) : Prop :=
  ∀ i, (scheme C).presheaf.map (eqToHom (modelOpen_eq C M i)).op
      (PlaneCurveCharts.chartPolynomials C i (dehomogenize ℚ i h)) =
    globalCoefficient C M m i s

def HasZeroDivisor (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C)
    (M : Comparison) (m : ℤ) (s : Γ(twist C M m, ⊤)) (H : Divisor C) : Prop :=
  ∀ (P : ClosedPoint C) (i : Fin 3) (hi : P.val ∈ modelOpen C M i),
    sectionOrder C hC M m P i hi s = (H P : WithTop ℤ)

/-- The product over the empty positive support has degree zero and equals 1. -/
def DenominatorExists : Prop :=
  ∀ (C : Data ℚ) (_ : 2 ≤ C.degree) (hC : IsSmooth C) (hI : IsGeometricallyIntegral C)
    (entries : RationalDivisorInput C) (D : Divisor C) (_ : RepresentsDivisor C entries D)
    (M : Comparison),
    letI : GeometricallyIntegral (structureMap C) := hI
    letI : IsIntegral (scheme C) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
    ∃ (a : ClosedPoint C → Fin 3 → ℚ) (m : ℕ) (h : MvPolynomial (Fin 3) ℚ)
      (s : Γ(twist C M m, ⊤)) (H : Divisor C),
      (∀ P ∈ positiveSupport C D, a P ≠ 0 ∧
        ∃ v : RationalTriple C, RepresentsPoint C v P ∧
          MvPolynomial.eval v.coordinates (lineForm (a P)) = 0) ∧
      m = ∑ P ∈ positiveSupport C D, (D P).toNat ∧
      h = ∏ P ∈ positiveSupport C D, lineForm (a P) ^ (D P).toNat ∧
      (h = 1 ∧ m = 0 ∨ (positiveSupport C D).Nonempty) ∧
      h.IsHomogeneous m ∧ RepresentsForm C M m h s ∧
      (∀ (i : Fin 3) [Nonempty (modelOpen C M i)], genericCoefficient C M m i s ≠ 0) ∧
      HasZeroDivisor C hC M m s H ∧ ∀ P, max 0 (D P) ≤ H P

/-- Multiplication by a denominator section, with the inverse computed by the
ratio of the two sections in any nonempty chart. -/
def ClearingEquivalence : Prop :=
  ∀ (C : Data ℚ) (hC : IsSmooth C) (hI : IsGeometricallyIntegral C)
    (D : Divisor C) (M : Comparison) (m : ℤ) (s : Γ(twist C M m, ⊤)) (H : Divisor C),
    letI : GeometricallyIntegral (structureMap C) := hI
    letI : IsIntegral (scheme C) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
    letI : Module ℚ (functionField C) := Module.compHom _ (fieldScalars C)
    letI : Module ℚ Γ(twist C M m, ⊤) := Module.compHom _ (baseScalars C)
    HasZeroDivisor C hC M m s H → (∀ P, max 0 (D P) ≤ H P) →
    (∀ (i : Fin 3) [Nonempty (modelOpen C M i)], genericCoefficient C M m i s ≠ 0) →
    ∃ (L : Submodule ℚ (functionField C)) (V : Submodule ℚ Γ(twist C M m, ⊤))
      (e : L ≃ₗ[ℚ] V),
      (L : Set (functionField C)) = riemannRoch C hC D ∧
      (V : Set Γ(twist C M m, ⊤)) =
        {t | ∀ (P : ClosedPoint C) (i : Fin 3) (hi : P.val ∈ modelOpen C M i),
          (↑(H P - D P) : WithTop ℤ) ≤ sectionOrder C hC M m P i hi t} ∧
      (∀ (f : L) (i : Fin 3) [Nonempty (modelOpen C M i)],
        genericCoefficient C M m i (e f).val = f.val * genericCoefficient C M m i s) ∧
      ∀ (t : V) (i : Fin 3) [Nonempty (modelOpen C M i)],
        (e.symm t).val = genericCoefficient C M m i t.val / genericCoefficient C M m i s

end Specs.JointGeometry.PlaneCurveClear
