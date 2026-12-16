import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Bracket
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApTopBracket
import Mathlib.Algebra.BigOperators.Fin

namespace ShiftLimits.Classical.Bracket

open OrdinaryV89.ApTopBracket
open scoped BigOperators _root_.Classical

theorem coefficient_formula : Specs.ShiftLimits.Classical.Bracket.CoefficientFormula :=
  OrdinaryV89.ApTopBracket.coefficient_formula

theorem symmetric_multilinearity : Specs.ShiftLimits.Classical.Bracket.SymmetricMultilinearity := by
  intro A B R K _ _ _ _ _ β firstBlock hpos htotal
  obtain ⟨m, hm, hperm⟩ :=
    OrdinaryV89.ApTopBracket.symmetric_multilinearity (K := K) β firstBlock hpos htotal (1 : K)
  exact ⟨m, fun slope => by simpa only [smul_eq_mul, mul_one] using hm slope, hperm⟩

open Specs.ShiftLimits.Classical.Bracket (exampleDegrees)

private theorem example_coefficients {K : Type*} [Field K] (v : Fin 2 → Fin 2 → K) :
    slotCoefficient (removeOne (totalDegree exampleDegrees) 0) v =
      v 0 0 * v 1 1 + v 0 1 * v 1 0 ∧
    slotCoefficient (removeOne (totalDegree exampleDegrees) 1) v =
      v 0 0 * v 1 0 := by
  constructor <;>
    simp [slotCoefficient, slopePolynomial, Fin.prod_univ_two, Fin.sum_univ_two,
      add_mul, mul_add, MvPolynomial.C_mul_X_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
      Finsupp.ext_iff, Fin.forall_fin_two, removeOne, totalDegree, exampleDegrees,
      Finsupp.single_apply, Finset.filter_eq', add_comm]

theorem repeated_variable_example : Specs.ShiftLimits.Classical.Bracket.RepeatedVariableExample := by
  intro K _ _ slope
  have hpos : ∀ b, 0 < degree (exampleDegrees b) := by
    simp only [Fin.forall_fin_two, degree, Fin.sum_univ_two]
    decide
  have htotal : (∑ b, degree (exampleDegrees b)) = Fintype.card (Option (Fin 2)) := by
    simp [degree, Fin.sum_univ_two, exampleDegrees, Finset.filter_eq']
  rw [coefficient_formula exampleDegrees 0 hpos htotal]
  have hc := example_coefficients (fun i => slope (some i))
  simp [Fin.sum_univ_two, Fin.prod_univ_two, multiFactorial,
    removeOne, totalDegree, exampleDegrees, Finset.filter_eq', hc.1, hc.2, mul_assoc]

end ShiftLimits.Classical.Bracket
