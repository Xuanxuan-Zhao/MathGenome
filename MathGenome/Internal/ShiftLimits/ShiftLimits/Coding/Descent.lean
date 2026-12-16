import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Descent
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDescent
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws

open OrdinaryV89
open CodingModelSpec
open MeasureTheory

namespace ShiftLimits.Coding.Descent

open DescentSpec

noncomputable section

abbrev phase := @CodingRowsSpec.phase
abbrev rowIndices := @CodingRowsSpec.rowIndices
abbrev rowAverage := @CodingRowsSpec.rowAverage
abbrev phaseAverage := @CodingRowsSpec.phaseAverage
abbrev intervalAverage := @CodingRowsSpec.intervalAverage
abbrev primeWeight := @CodingRowsSpec.primeWeight

abbrev descend := @CodingDescentSpec.descend
abbrev rowMessage := @CodingDescentSpec.rowMessage
abbrev rowWord := @CodingDescentSpec.rowWord

private theorem ratio_mul_eq (p s : ℕ+) : (s.val : ℝ) / p.val * p.val = s.val :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr p.property.ne')

theorem law : lawStatement := CodingDescent.law

theorem density : densityStatement := by
  intro Ω _ P N D p s hps
  exact CodingDescent.density D p s _ hps (ratio_mul_eq p s).symm.le

theorem information : informationStatement := CodingDescent.information

theorem coordinates : coordinatesStatement := CodingDescent.coordinates

theorem readable : readableStatement := CodingDescent.readable

theorem entropy : entropyStatement := CodingDescent.entropy

theorem error : errorStatement := by
  intro Ω _ P N D p s O hps hprimes
  exact CodingDescent.error D p s O _ hps (ratio_mul_eq p s).symm.le hprimes

open private haar_map from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw in
theorem rowMean : rowMeanStatement := by
  intro Ω _ P t L s _ _
  exact CodingRowLaws.rowMean (P.M t) P.z ⟨P.measurable_z, haar_map P t⟩ L s

theorem rowIntersection : rowIntersectionStatement := CodingRowLaws.rowIntersection

theorem rowAverageAtPhase : rowAverageAtPhaseStatement := CodingRows.rowAverageAtPhase

theorem primeWeightMean : primeWeightMeanStatement := CodingRowLaws.primeWeightMean

theorem primeWeightSecondMoment : primeWeightSecondMomentStatement :=
  CodingRowLaws.primeWeightSecondMoment

theorem primeWeightsIndependent : primeWeightsIndependentStatement :=
  CodingRowLaws.primeWeightsIndependent

end

end ShiftLimits.Coding.Descent
