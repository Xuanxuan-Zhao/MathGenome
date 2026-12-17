import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayRecords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecords

open MeasureTheory
open scoped ComplexConjugate

namespace ComplexShiftLimits.Companion.ArrayRecords

open OrdinaryV89 (zeroExtend prefixIndices mem_prefixIndices)
open OrdinaryV89.AffineRecords (Phases phaseLaw)

noncomputable section

abbrev multiplierFactors := @ArrayRecordsSpec.multiplierFactors
abbrev sample := @ArrayRecordsSpec.sample
abbrev finiteLaw := @ArrayRecordsSpec.finiteLaw
abbrev rowLaw := @ArrayRecordsSpec.rowLaw
abbrev ConvergesAt := @ArrayRecordsSpec.ConvergesAt
abbrev PrefixLimits := @ArrayRecordsSpec.PrefixLimits
abbrev shiftBy := @ArrayRecordsSpec.shiftBy
abbrev shift := @ArrayRecordsSpec.shift
abbrev dilate := @ArrayRecordsSpec.dilate
abbrev reverseDilation := @ArrayRecordsSpec.reverseDilation

theorem measurableSample : ArrayRecordsSpec.measurableSampleStatement := by
  intro k α v hv N
  apply measurable_from_prod_countable_right
  intro n
  simp only [ArrayRecordsSpec.sample]
  apply Measurable.prodMk measurable_const
  apply Measurable.prodMk measurable_const
  apply Measurable.prodMk measurable_id
  refine measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun a =>
    measurable_pi_iff.mpr fun b => ?_
  apply Measurable.subtype_mk
  change Measurable fun ζ : Phases k =>
    (ζ j : ℂ) * conj (α j (a : ℕ) : ℂ) * zeroExtend (v j) ((a : ℕ) * (n : ℤ) + b)
  exact ((Circle.measurable_coe.comp (measurable_pi_apply j)).mul_const _).mul_const _

theorem finiteLawProbability : ArrayRecordsSpec.finiteLawProbabilityStatement := by
  intro k α v hv N t hcut
  have hone : 1 ∈ prefixIndices (4 * t * N) :=
    (mem_prefixIndices _ _).mpr ⟨Nat.one_pos, by exact_mod_cast hcut⟩
  let : IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (↑(prefixIndices (4 * t * N)) : Set ℕ)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn
      (prefixIndices _).finite_toSet ⟨1, hone⟩
  unfold ArrayRecordsSpec.finiteLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (measurableSample α v hv N).aemeasurable).mpr inferInstance

end

end ComplexShiftLimits.Companion.ArrayRecords
