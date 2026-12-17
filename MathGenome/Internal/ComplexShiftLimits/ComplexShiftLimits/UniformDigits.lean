import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.UniformDigits
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSampling
import Batteries.Tactic.OpenPrivate

namespace ComplexShiftLimits.UniformDigits

open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory
open Specs.OrdinaryV89.ApSampling (unitLaw binaryDigit binaryValue uniformStream)
open scoped ENNReal

theorem dyadicConvention : Specs.ComplexShiftLimits.UniformDigits.dyadicConvention :=
  OrdinaryV89.ApSampling.dyadicConvention

theorem independentFairDigits : Specs.ComplexShiftLimits.UniformDigits.independentFairDigits :=
  OrdinaryV89.ApSampling.independentFairDigits

open private fairBit_singleton from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSampling

theorem finiteDigitPattern : Specs.ComplexShiftLimits.UniformDigits.finiteDigitPattern := by
  intro positions bits
  obtain ⟨hmeas, hindep, hlaw⟩ := OrdinaryV89.ApSampling.independentFairDigits
  let cylinder := fun n => binaryDigit n ⁻¹' ({bits n} : Set Bool)
  have hset : {x | ∀ n ∈ positions, binaryDigit n x = bits n} =
      ⋂ n ∈ positions, cylinder n := by
    ext x
    simp [cylinder]
  have hmeasCylinder (n : ℕ) : MeasurableSet (cylinder n) :=
    (hmeas n) (measurableSet_singleton _)
  rw [hset]
  refine ⟨positions.measurableSet_biInter (fun n _ => hmeasCylinder n), ?_⟩
  rw [hindep.measure_inter_preimage_eq_mul positions
    (sets := fun n => {bits n}) (fun _ _ => measurableSet_singleton _)]
  have hbit (n : ℕ) : unitLaw (binaryDigit n ⁻¹' {bits n}) = (1 / 2 : ℝ≥0∞) := by
    rw [show unitLaw (binaryDigit n ⁻¹' {bits n}) = (unitLaw.map (binaryDigit n)) {bits n} from
      (Measure.map_apply (hmeas n) (measurableSet_singleton _)).symm,
      hlaw, fairBit_singleton]
    norm_num [ENNReal.ofReal_div_of_pos]
  simp only [hbit, Finset.prod_const]

theorem independentUniformStreams :
    Specs.ComplexShiftLimits.UniformDigits.independentUniformStreams :=
  OrdinaryV89.ApSampling.independentUniformStreams

theorem streamsOfUniform : Specs.ComplexShiftLimits.UniformDigits.streamsOfUniform := by
  intro Ω _ μ _ U hU hLaw ι positions hinj
  obtain ⟨hm, hrange, hae, hindep, hpush⟩ :=
    OrdinaryV89.ApSampling.independentUniformStreams positions hinj
  have hm' (i : ι) : Measurable (uniformStream positions i ∘ U) := (hm i).comp hU
  have hpush' (i : ι) : μ.map (uniformStream positions i ∘ U) = unitLaw := by
    rw [← Measure.map_map (hm i) hU, hLaw, hpush]
  refine ⟨hm', fun i ω => hrange i (U ω), ?_, ?_, hpush'⟩
  · intro i
    have h : ∀ᵐ x ∂μ.map U, uniformStream positions i x =
        binaryValue (fun n => binaryDigit (positions (i, n)) x) := hLaw ▸ hae i
    exact ae_of_ae_map hU.aemeasurable h
  · apply (iIndepFun_iff_map_fun_eq_infinitePi_map hm').2
    change μ.map ((fun x i => uniformStream positions i x) ∘ U) = _
    rw [← Measure.map_map (measurable_pi_iff.2 hm) hU, hLaw,
      hindep.map_fun_eq_infinitePi_map hm]
    simp only [hpush, hpush']

end ComplexShiftLimits.UniformDigits
