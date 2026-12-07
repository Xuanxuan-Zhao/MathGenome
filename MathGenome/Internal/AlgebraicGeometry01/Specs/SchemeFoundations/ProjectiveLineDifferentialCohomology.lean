import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DifferentialChernClasses

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DifferentialChernClasses
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.RelativeProjectiveSpace
open scoped AlgebraicGeometry Polynomial

universe u

namespace Specs.SchemeFoundations.ProjectiveLineDifferentialCohomology

/-- The coordinate of a Laurent form in the quotient by the two chart images. -/
def QuotientLaurentFormsStatement : Prop :=
  ∀ (k : Type u) [Field k],
    let B := LinearMap.range (lineFormRestriction k 0) ⊔
      LinearMap.range (lineFormRestriction k 1)
    ∃ e : (LaurentPolynomial k ⧸ B) ≃ₗ[k] k,
      (∀ f : LaurentPolynomial k, e (Submodule.Quotient.mk f) = laurentResidue k f) ∧
      e (Submodule.Quotient.mk (LaurentPolynomial.T (-1))) = 1

/-- The local and Čech calculation on every standard-chart witness for P¹. -/
def ProjectiveLineFormsStatement : Prop :=
  ∀ (k : Type u) [Field k] (C : StandardCharts (base k) 1),
    ∃ A : ProjectiveLineCalculation k C,
      HasComparison (lineStructure k) (lineOpens C) ∧
      (∃ g : Γ(projectiveLine k, lineOverlap C)ˣ, (g : Γ(projectiveLine k, lineOverlap C)) =
        overlapCoordinate C) ∧
      ∀ g : Γ(projectiveLine k, lineOverlap C)ˣ,
        (g : Γ(projectiveLine k, lineOverlap C)) = overlapCoordinate C →
        A.aW ((relativeDifferential (lineStructure k)).d
            (X := op (lineOverlap C)) (↑(g⁻¹) : Γ(projectiveLine k, lineOverlap C))) =
          -LaurentPolynomial.T (-2) ∧
        A.aW (dlog (lineStructure k) (lineOverlap C) g⁻¹) = -LaurentPolynomial.T (-1) ∧
        laurentResidue k (A.aW (dlog (lineStructure k) (lineOverlap C) g⁻¹)) = -1

end Specs.SchemeFoundations.ProjectiveLineDifferentialCohomology
