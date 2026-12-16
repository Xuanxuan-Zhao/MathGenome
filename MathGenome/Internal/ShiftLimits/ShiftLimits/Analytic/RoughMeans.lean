import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.RoughMeans
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RoughDensity
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RoughMean
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RoughStability
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ScalarDistance

namespace ShiftLimits.RoughMeans

open Filter LocalUniformity RoughMeansSpec

theorem minimumDistanceAttained : minimumDistanceAttainedStatement :=
  OrdinaryV89.RoughMean.minimumDistanceAttained

theorem roughHalasz : roughHalaszStatement := by
  obtain ⟨C, X₀, hC, hX₀, hmean⟩ := OrdinaryV89.RoughMean.roughHalasz
  refine ⟨C, X₀, hC, hX₀, ?_⟩
  intro X hX b hb hcases q _ ψ hψ hq
  have hmul : CompletelyMultiplicative b := by
    rcases hcases with hnormalized | hzero
    · exact hnormalized.2
    · intro m n hm hn
      rw [hzero _ (Nat.mul_pos hm hn), hzero _ hm, hzero _ hn, zero_mul]
  rw [Real.sqrt_eq_rpow] at hq
  exact hmean X hX b hb hmul (hcases.imp And.left id) ψ hψ hq

theorem roughLog : roughLogStatement := by
  obtain ⟨C, X₀, hC, hX₀, hlog⟩ := OrdinaryV89.RoughMean.roughLog
  refine ⟨C, X₀, hC, hX₀, ?_⟩
  intro X hX b hb hmul q _ ψ hψ hq
  rw [Real.sqrt_eq_rpow] at hq
  exact hlog X hX b hb hmul.2 hmul.1 ψ hψ hq

theorem roughStability : roughStabilityStatement :=
  OrdinaryV89.RoughStability.rough_stability

theorem centeredMaximizer : centeredMaximizerStatement :=
  OrdinaryV89.RoughStability.centered_maximizer

theorem selectedFrequencyStability : selectedFrequencyStabilityStatement := by
  obtain ⟨C, X₀, hC, _, hstable⟩ := roughStability
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, centeredMaximizer] with X hX hcenter
  intro f a hf ha ht
  have hbounded := ModelData.completeExtension_one_bounded f hf
  have hnormalized : OrdinaryV89.CompletelyMultiplicative (completeExtension f) :=
    ⟨ModelData.completeExtension_one f, ModelData.completeExtension_multiplicative f⟩
  exact hstable X hX (completeExtension f) hbounded (Or.inl hnormalized)
    a.xi.character a.xi.primitive ha.1.1 a.tau (hcenter.2 f a ha ht)

theorem roughCountAsymptotic : roughCountAsymptoticStatement := by
  intro J hJ
  obtain ⟨C, hC, hcount⟩ := OrdinaryV89.RoughDensity.rough_count_asymptotic J hJ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcount] with X hX
  exact fun Z hZ => hX Z hZ.1 hZ.2

theorem smoothTail : smoothTailStatement :=
  OrdinaryV89.RoughDensity.smooth_tail

theorem densityScale : densityScaleStatement :=
  OrdinaryV89.RoughDensity.density_scale

theorem minimumDistanceLowerBound : minimumDistanceLowerBoundStatement :=
  OrdinaryV89.ScalarDistance.minimumDistanceLowerBound

theorem coefficientSize : coefficientSizeStatement :=
  OrdinaryV89.RoughDensity.coefficient_size

theorem coefficientBound : coefficientBoundStatement :=
  OrdinaryV89.ScalarDistance.coefficientBound

theorem distanceBoundOfCoefficient : distanceBoundOfCoefficientStatement :=
  OrdinaryV89.ScalarDistance.distanceBoundOfCoefficient

end ShiftLimits.RoughMeans
