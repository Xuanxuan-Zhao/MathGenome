import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.PrimeSteps
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePrimeSteps

namespace ShiftLimits.Coding.PrimeSteps

open LocalUniformity (finiteAverage primeBand)
open OrdinaryV89 (blockInterval)
open OrdinaryV89.AffineSignedEmbeddingSpec (addresses innerMean primeIndices)

private theorem blockIntegers (P : ℕ) :
    (blockInterval P).integers = Finset.Ico (0 : ℤ) (P : ℤ) := by
  simpa [blockInterval, OrdinaryV89.AffineCubeTransferSpec.translatedBlock] using
    OrdinaryV89.AffineCubeTransfer.translatedBlockIntegers 0 P

theorem primeSteps : PrimeStepsSpec.primeStepsStatement := by
  intro l d hl hinj hd
  obtain ⟨C, hC, P₀, hsteps⟩ := OrdinaryV89.AffinePrimeSteps.primeSteps d hl hinj hd
  refine ⟨C, hC, P₀, ?_⟩
  intro P hP f v hf hv
  have hf' : ∀ i ∈ (blockInterval P).integers, ‖f i‖ ≤ 1 := by
    simpa only [blockIntegers] using hf
  have hv' (j : Fin l) (a : ℤ) (ha : a ∈ addresses P (d j)) : ‖v j a‖ ≤ 1 := by
    obtain ⟨⟨i, p⟩, hip, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hi, hp⟩ := Finset.mem_product.mp hip
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp (show p ∈ primeIndices P from hp)
    exact hv j i (by simpa only [blockIntegers] using hi) q hq
  simpa only [finiteAverage, Finset.expect_eq_sum_div_card, innerMean, blockIntegers] using
    hsteps P hP f v hf' hv'

end ShiftLimits.Coding.PrimeSteps
