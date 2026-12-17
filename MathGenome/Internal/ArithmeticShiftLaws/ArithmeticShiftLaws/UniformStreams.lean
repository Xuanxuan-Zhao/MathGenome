import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.UniformStreams
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.UniformDigits

namespace ArithmeticShiftLaws.UniformStreams

open Set MeasureTheory
open Specs.OrdinaryV89.ApSampling (unitLaw binaryDigit uniformStream)

theorem intervalLaws : Specs.ArithmeticShiftLaws.UniformStreams.intervalLaws := by
  exact ⟨restrict_Ioo_eq_restrict_Ico.symm, restrict_Ico_eq_restrict_Icc⟩

theorem dyadicConvention : Specs.ArithmeticShiftLaws.UniformStreams.dyadicConvention := by
  refine ⟨ComplexShiftLimits.UniformDigits.dyadicConvention, ?_⟩
  intro Ω _ μ U hU hLaw
  have hNull : ∀ᵐ x ∂μ.map U, x ∉ range (fun a : ℕ × ℤ => (a.2 : ℝ) / (2 : ℝ)^a.1) := by
    rw [hLaw, ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      ComplexShiftLimits.UniformDigits.dyadicConvention.1
  exact ae_of_ae_map hU.aemeasurable hNull

theorem finiteDigitPattern : Specs.ArithmeticShiftLaws.UniformStreams.finiteDigitPattern := by
  intro Ω _ μ U hU hLaw positions bits
  obtain ⟨hEvent, hProbability⟩ := ComplexShiftLimits.UniformDigits.finiteDigitPattern positions bits
  refine ⟨hU hEvent, ?_⟩
  calc
    _ = (μ.map U) {x | ∀ n ∈ positions, binaryDigit n x = bits n} :=
      (Measure.map_apply hU hEvent).symm
    _ = _ := hLaw ▸ hProbability

theorem streamsOfUniform : Specs.ArithmeticShiftLaws.UniformStreams.streamsOfUniform :=
  ComplexShiftLimits.UniformDigits.streamsOfUniform

theorem countableStreams : Specs.ArithmeticShiftLaws.UniformStreams.countableStreams := by
  intro Ω _ μ _ U hU hLaw ι _
  obtain ⟨encode, hEncode⟩ := exists_injective_nat ι
  let positions : ι × ℕ → ℕ := fun p => Nat.pair (encode p.1) p.2
  have hPositions : Function.Injective positions := by
    intro p q h
    obtain ⟨hIndex, hDigit⟩ := Nat.pair_eq_pair.mp h
    exact Prod.ext (hEncode hIndex) hDigit
  have hStreams := streamsOfUniform μ hU hLaw positions hPositions
  refine ⟨positions, hPositions, fun i _ _ h => Nat.pair_lt_pair_right (encode i) h, hStreams, ?_⟩
  obtain ⟨hMeas, _, hValue, _, hMarginal⟩ := hStreams
  apply ae_all_iff.2
  intro i
  have hOpen : ∀ᵐ ω ∂μ, uniformStream positions i (U ω) ∈ Ioo 0 1 := by
    apply ae_of_ae_map (hMeas i).aemeasurable
    rw [hMarginal i, intervalLaws.1]
    exact ae_restrict_mem measurableSet_Ioo
  exact (hValue i).and hOpen

end ArithmeticShiftLaws.UniformStreams
