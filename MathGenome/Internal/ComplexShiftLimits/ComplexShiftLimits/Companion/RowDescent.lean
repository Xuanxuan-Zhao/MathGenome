import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CommonData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RowDescent
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Descent

namespace ComplexShiftLimits.Companion.RowDescent

open OrdinaryV89 RowDescentSpec

noncomputable section

abbrev descend := @CodingDescentSpec.descend
@[instance_reducible] def background : backgroundType := @CodingDescentSpec.background
abbrev rowMessage := @CodingDescentSpec.rowMessage
abbrev rowWord := @CodingDescentSpec.rowWord

theorem law : lawStatement := ShiftLimits.Coding.Descent.law

open private descend_preserving from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDescent in
theorem unconditionalLaw : unconditionalLawStatement := by
  intro Ω _ M N D p s
  exact descend_preserving D p s

theorem density : densityStatement := CodingDescent.density

theorem information : informationStatement := ShiftLimits.Coding.Descent.information

theorem coordinates : coordinatesStatement := ShiftLimits.Coding.Descent.coordinates

theorem readable : readableStatement := ShiftLimits.Coding.Descent.readable

theorem entropy : entropyStatement := ShiftLimits.Coding.Descent.entropy

theorem error : errorStatement := ShiftLimits.Coding.Descent.error

theorem errorComparison : errorComparisonStatement := by
  intro Ω _ M N D p s O c hc
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property
  have hratio : (s.val : ℝ) / p.val ≤ c := (div_le_iff₀ hp).2 hc
  have hnonneg : 0 ≤ (s.val : ℝ) / p.val := div_nonneg (Nat.cast_nonneg _) hp.le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnonneg hratio 2)
    (CodingCode.error_nonneg D O 1)

end

end ComplexShiftLimits.Companion.RowDescent
