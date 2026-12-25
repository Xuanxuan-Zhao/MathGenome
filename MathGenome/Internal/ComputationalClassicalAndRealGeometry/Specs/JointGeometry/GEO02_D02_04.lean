import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_04_Sections
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_04_Jets
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry TensorProduct Polynomial

universe u

namespace Specs.JointGeometry.PlaneCurveSectionsAndJets

open PlaneCurve PlaneCurveCharts PlaneCurveSections PlaneCurveJets
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (Equation)
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.ProjectiveDehomogenization (dehomogenize)

variable {k : Type u} [Field k]

/-- The degree-`m` part of multiplication by the defining form. -/
def multiplyEquation (C : Data k) (m : ℕ) (hd : C.degree ≤ m) :
    Equation k (m - C.degree) →ₗ[k] Equation k m where
  toFun q := ⟨C.equation.val * q.val,
    by
      change (C.equation.val * q.val).IsHomogeneous m
      simpa only [Nat.add_sub_of_le hd] using
        MvPolynomial.IsHomogeneous.mul C.equation.property q.property⟩
  map_add' p q := Subtype.ext (mul_add _ _ _)
  map_smul' a p := Subtype.ext (mul_smul_comm _ _ _)

abbrev EquationMultiplesType := ∀ {k : Type u} [Field k] (_C : Data k) (m : ℕ),
  Submodule k (Equation k m)

/-- The denominator is zero when the complementary homogeneous degree is negative. -/
def equationMultiples : EquationMultiplesType.{u} :=
  fun C m => if hd : C.degree ≤ m then LinearMap.range (multiplyEquation C m hd) else ⊥

/-- Restriction identifies the homogeneous quotient with the actual global sections.
For each separable coordinate presentation the finite substitution both computes the
jet of the section and detects whether that jet vanishes in the original local ring. -/
def GlobalSectionsAndJets : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k), IsSmooth C → IsGeometricallyIntegral C →
    ∀ (M : ProjectiveComparison (.of k) 2) (m : ℕ),
    ∃ E : (Equation k m ⧸ equationMultiples C m) ≃ₗ[k] Sections C M m,
      (∀ (p : Equation k m) (i : Fin 3),
        (twist C M (m : ℤ)).presheaf.map
          (homOfLE le_top : modelOpen C M i ⟶ ⊤).op (E (Submodule.Quotient.mk p)) =
          chartValue C M p i • chartFrame C M (m : ℤ) i) ∧
      ∀ (i : Fin 3) (K : Type u) [Field K] [Algebra k K]
        [Module.Finite k K] [Algebra.IsSeparable k K]
        (x : Indices i → K), MvPolynomial.aeval x (equation C i) = 0 →
        ∃ (P : ClosedPoint C) (hi : P.val ∈ standardOpen C i)
          (hU : modelOpen C M i = standardOpen C i),
          let L := residueField C P
          letI : Algebra k L := (residueScalars C P).toAlgebra
          ∃ ι : L →ₐ[k] K,
            ι.toRingHom.comp (evaluation C P i hi) = (MvPolynomial.aeval x).toRingHom ∧
            (∃ v : Indices i, MvPolynomial.aeval x (MvPolynomial.pderiv v (equation C i)) ≠ 0) ∧
            ∀ v : Indices i, MvPolynomial.aeval x (MvPolynomial.pderiv v (equation C i)) ≠ 0 →
            ∀ N, ∃ (s : L →+* Jet C P N),
              letI : Algebra L (Jet C P N) := s.toAlgebra
              letI : Algebra L K := ι.toRingHom.toAlgebra
              ∃ (e : K ⊗[L] Jet C P N ≃ₐ[K] Truncated K N)
                (J : Sections C M m →ₗ[k] Truncated K N),
                Function.Injective (fun a : Jet C P N => e (1 ⊗ₜ[L] a)) ∧
                (∀ a : Sections C M m,
                  J a = e (1 ⊗ₜ[L] jet C M (m : ℤ) P i (hU.symm ▸ hi) N a)) ∧
                (∀ p : Equation k m, J (E (Submodule.Quotient.mk p)) =
                  formEvaluation C i x v N p.val) ∧
                (∀ p : Equation k m, p ∈ equationMultiples C m →
                  formEvaluation C i x v N p.val = 0) ∧
                ∀ p : Equation k m,
                  ∃ F f : Expression k (Indices i),
                    F.polynomial = equation C i ∧ f.polynomial = dehomogenize k i p.val ∧
                    J (E (Submodule.Quotient.mk p)) = Ideal.Quotient.mk _
                      (∑ n ∈ Finset.range N, Polynomial.monomial n
                        (Expression.coefficient
                          (Expression.chartCoefficients x v (Expression.solutionCoefficients F x v N))
                          f n))

end Specs.JointGeometry.PlaneCurveSectionsAndJets
