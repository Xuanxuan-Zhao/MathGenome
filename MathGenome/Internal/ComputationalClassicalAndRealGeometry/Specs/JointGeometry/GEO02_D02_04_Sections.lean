import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_PlaneCurve

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionsFunctor)

universe u

namespace Specs.JointGeometry.PlaneCurveSections

open Specs.JointGeometry.PlaneCurve
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence
  (Equation chartEquation chart_preimage)
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (chart)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

/-- Sections of the actual pulled-back twist, with scalars from the curve's structure map. -/
abbrev Sections (C : Data k) (M : ProjectiveComparison (.of k) 2) (m : ℕ) :=
  (sectionsFunctor (Over.mk (structureMap C))).obj (twist C M (m : ℤ))

/-- The image of the dehomogenized form under the curve's chart ring map. -/
def chartValue (C : Data k) (M : ProjectiveComparison (.of k) 2) {m : ℕ}
    (p : Equation k m) (i : Fin 3) : Γ(scheme C, modelOpen C M i) :=
  (modelInclusion C M).app (chart M.G {i})
    ((M.C.compare.inv.appLE _ _ (by
      rw [← chart_preimage M i]
      rw [← Scheme.Hom.comp_preimage, Iso.inv_hom_id, Scheme.Hom.id_preimage])) (chartEquation p i))

/-- Restriction of ternary forms to the plane curve, characterized on each chart
by the coefficient (p/X_i^m) in the restricted frame. -/
def RestrictionStatement : Prop :=
  ∀ {k : Type u} [Field k] (C : Data k), IsSmooth C → IsGeometricallyIntegral C →
    ∀ (M : ProjectiveComparison (.of k) 2) (m : ℕ),
    ∃ r : Equation k m →ₗ[k] Sections C M m,
      (∀ (p : Equation k m) (i : Fin 3),
        (twist C M (m : ℤ)).presheaf.map
          (homOfLE le_top : modelOpen C M i ⟶ ⊤).op (r p) =
          chartValue C M p i • chartFrame C M (m : ℤ) i) ∧
      Function.Surjective r ∧
      (∀ p, r p = 0 ↔ p = 0 ∨
        (C.degree ≤ m ∧ ∃ q : Equation k (m - C.degree),
          p.val = C.equation.val * q.val))

end Specs.JointGeometry.PlaneCurveSections
