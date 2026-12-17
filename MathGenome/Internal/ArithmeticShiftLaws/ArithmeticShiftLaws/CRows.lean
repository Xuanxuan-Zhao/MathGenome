import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CRows
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CRowData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.RowDescent

open OrdinaryV89
open ComplexShiftLimits.Companion

namespace ArithmeticShiftLaws.CRows

noncomputable section

open CRowsSpecs

abbrev divisibilityWeight : divisibilityWeightType := @CodingRowsSpec.divisibilityWeight

theorem rowMean : rowMeanStatement := RowOperations.rowMean

theorem rowIntersection : rowIntersectionStatement := by
  intro L s t _ _ _ hst z F
  exact RowOperations.rowIntersection ℝ L s t hst z F

theorem rowIntersectionCountMean : rowIntersectionCountMeanStatement :=
  RowOperations.rowIntersectionCountMean

theorem primeWeightMean : primeWeightMeanStatement := RowOperations.primeWeightMean

theorem primeWeightSecondMoment : primeWeightSecondMomentStatement :=
  RowOperations.primeWeightSecondMoment

theorem primeWeightsIndependent : primeWeightsIndependentStatement :=
  RowOperations.primeWeightsIndependent

abbrev downstairsCutoff : downstairsCutoffType := @CodingDescentSpec.downstairsCutoff

abbrev descend : descendType := @CodingDescentSpec.descend

@[instance_reducible] def background : backgroundType := @CodingDescentSpec.background

abbrev rowMessage : rowMessageType := @CodingDescentSpec.rowMessage

abbrev rowWord : rowWordType := @CodingDescentSpec.rowWord

theorem law : lawStatement := RowDescent.law

theorem unconditionalLaw : unconditionalLawStatement := RowDescent.unconditionalLaw

theorem density : densityStatement := by
  intro Ω mΩ A N D P s hPs
  have hratio : (s.val : ℝ) ≤ ((s.val : ℝ) / P.val) * P.val := by
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr P.ne_zero)]
  exact RowDescent.density D P s ((s.val : ℝ) / P.val) hPs hratio

theorem prefixDomination : prefixDominationStatement := by
  intro Ω mΩ A N D P s C₁ hPs hs
  exact (RowDescent.density D P s C₁ hPs hs).2

theorem information : informationStatement := RowDescent.information

theorem coordinates : coordinatesStatement := by
  intro Ω mΩ A N D P s O hPs hprimes
  filter_upwards [RowDescent.coordinates D P s O hPs hprimes] with x hx
  intro i hi
  obtain ⟨l, hindex, hletter, hword, hweight, _⟩ := hx i hi
  exact ⟨l, hindex, hletter, hword, hweight⟩

theorem readable : readableStatement := RowDescent.readable

theorem entropy : entropyStatement := RowDescent.entropy

theorem error : errorStatement := RowDescent.error

theorem errorComparison : errorComparisonStatement := RowDescent.errorComparison

end

end ArithmeticShiftLaws.CRows
