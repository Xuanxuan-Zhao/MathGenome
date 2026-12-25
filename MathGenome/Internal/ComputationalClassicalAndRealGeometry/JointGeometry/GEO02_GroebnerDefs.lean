import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs

/-! # Shared Gröbner-basis interface -/

namespace JointGeometry.Groebner

open MvPolynomial

open Specs.JointGeometry.Groebner

noncomputable abbrev leadingMonomial := @leadingMonomialValue
noncomputable abbrev initialIdeal := @initialIdealValue
noncomputable abbrev leadingMonomialIdeal := @leadingMonomialIdealValue

abbrev hasStandardSupport := @hasStandardSupportValue
abbrev hasIndivisibleSupport := @hasIndivisibleSupportValue
abbrev isGroebnerBasis := @isGroebnerBasisValue
abbrev isReducedGroebnerBasis := @isReducedGroebnerBasisValue
abbrev isStandardRepresentation := @isStandardRepresentationValue

noncomputable abbrev criticalPolynomial := @criticalPolynomialValue
abbrev isBoundedPairRepresentation := @isBoundedPairRepresentationValue

noncomputable abbrev divisionMultiplier := @divisionMultiplierValue
abbrev divisionStep := @divisionStepValue
abbrev isDivisionTrace := @isDivisionTraceValue

universe u v

variable {n : ℕ} {K : Type u} [Field K]

/-- For monic inputs, the critical polynomial is the oriented difference
of the two multiples with common leading monomial. -/
theorem criticalPolynomial_of_monic (m : MonomialOrder.{0, v} (Fin n))
    (g h : MvPolynomial (Fin n) K) (hg : m.leadingCoeff g = 1) (hh : m.leadingCoeff h = 1) :
    criticalPolynomial m g h =
      monomial ((m.degree g ⊔ m.degree h) - m.degree g) (1 : K) * g -
      monomial ((m.degree g ⊔ m.degree h) - m.degree h) (1 : K) * h := by
  change m.sPolynomial g h = _
  rw [m.sPolynomial_def, hg, hh]

/-- Every term of a critical polynomial lies strictly below the least
common multiple of the two leaders. -/
theorem criticalPolynomial_support_lt (m : MonomialOrder.{0, v} (Fin n))
    (g h : MvPolynomial (Fin n) K) (a : Fin n →₀ ℕ)
    (ha : a ∈ (criticalPolynomial m g h).support) :
    m.toSyn a < m.toSyn (m.degree g ⊔ m.degree h) := by
  have hne : m.sPolynomial g h ≠ 0 := by
    intro hz
    change a ∈ (m.sPolynomial g h).support at ha
    simp [hz] at ha
  exact (m.le_degree ha).trans_lt (m.degree_sPolynomial_lt_sup_degree hne)

end JointGeometry.Groebner
