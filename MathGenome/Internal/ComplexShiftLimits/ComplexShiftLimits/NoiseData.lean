import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Noise
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseData
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ComplexShiftLimits

noncomputable section

abbrev Angle := @NoiseDataSpec.Angle
abbrev MarkedPart := @NoiseDataSpec.MarkedPart
abbrev MarkedPartition := @NoiseDataSpec.MarkedPartition
abbrev JumpMeasure := @NoiseDataSpec.JumpMeasure
abbrev noisePrincipalAngle := @NoiseDataSpec.principalAngle
abbrev sizeIntensity := @NoiseDataSpec.sizeIntensity
abbrev angleEnergy := @NoiseDataSpec.angleEnergy
abbrev IsNoiseIntensity := @NoiseDataSpec.IsNoiseIntensity
abbrev sizeStrip := @NoiseDataSpec.sizeStrip
abbrev markStrip := @NoiseDataSpec.markStrip
abbrev IsNoiseDisintegration := @NoiseDataSpec.IsNoiseDisintegration
abbrev partitionMarkKernel := @NoiseDataSpec.partitionMarkKernel
abbrev markedPartitionLaw := @NoiseDataSpec.markedPartitionLaw
abbrev angleCentre := @NoiseDataSpec.angleCentre
abbrev truncatedAngleSum := @NoiseDataSpec.truncatedAngleSum
abbrev centredAngleSum := @NoiseDataSpec.centredAngleSum
abbrev IsCompensatedPartitionSum := @NoiseDataSpec.IsCompensatedPartitionSum
abbrev jumpIntegrand := @NoiseDataSpec.jumpIntegrand
abbrev jumpExponent := @NoiseDataSpec.jumpExponent
abbrev IsJumpLaw := @NoiseDataSpec.IsJumpLaw
abbrev rotatedNoiseLaw := @NoiseDataSpec.rotatedNoiseLaw
abbrev IsRepresentedNoise := @NoiseDataSpec.IsRepresentedNoise
abbrev primePartSize := @NoiseDataSpec.primePartSize
abbrev primeMarkMeasure := @NoiseDataSpec.primeMarkMeasure
abbrev stepMarkMeasure := @NoiseDataSpec.stepMarkMeasure
abbrev stepEnergy := @NoiseDataSpec.stepEnergy
abbrev noiseRotation := @NoiseDataSpec.noiseRotation
abbrev distinctPrimeAngleSum := @NoiseDataSpec.distinctPrimeAngleSum
abbrev stepAngleSum := @NoiseDataSpec.stepAngleSum
abbrev primeAngleLaw := @NoiseDataSpec.primeAngleLaw
abbrev stepAngleLaw := @NoiseDataSpec.stepAngleLaw

open private partAngleKernel from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseData

theorem partitionMarkKernelApply : NoiseDataSpec.partitionMarkKernelApplyStatement := by
  intro s κ _ a
  change Measure.infinitePi (fun i : ℕ => partAngleKernel s κ i a) = _
  congr 1
  funext i
  simp only [partAngleKernel, Kernel.piecewise_apply, Kernel.comap_apply, Kernel.const_apply,
    Set.mem_ofPred_eq]
  split_ifs <;> rfl

theorem stepEnergyIntegral : NoiseDataSpec.stepEnergyIntegralStatement := by
  intro K hK
  have hKmeas : Measurable K := by
    have h := (measurableExtendMark hK).comp
      (measurable_subtype_coe : Measurable ((↑) : PartSize → ℝ))
    simpa [Function.comp_def, NoiseSpec.extendMark] using h
  have hAngle : Measurable noisePrincipalAngle :=
    (Complex.measurable_arg.comp measurable_subtype_coe).subtype_mk
  have hGraph : Measurable (fun x : PartSize => (x, noisePrincipalAngle (K x))) :=
    measurable_id.prodMk (hAngle.comp hKmeas)
  unfold NoiseDataSpec.stepEnergy NoiseDataSpec.angleEnergy NoiseDataSpec.stepMarkMeasure
  exact lintegral_map ((measurable_subtype_coe.comp measurable_snd).pow_const 2).ennreal_ofReal hGraph

end

end ComplexShiftLimits
