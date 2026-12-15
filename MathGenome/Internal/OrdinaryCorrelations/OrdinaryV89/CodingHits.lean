import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingHits

open scoped BigOperators

namespace OrdinaryV89.CodingHits

open CodingHitsSpec

noncomputable section

abbrev eligiblePrimes : eligiblePrimesType := CodingHitsSpec.eligiblePrimes
abbrev hitPrimes : hitPrimesType := CodingHitsSpec.hitPrimes
abbrev originPrimes : originPrimesType := CodingHitsSpec.originPrimes
abbrev markAverage : markAverageType := @CodingHitsSpec.markAverage
abbrev hitWeight : hitWeightType := CodingHitsSpec.hitWeight
abbrev originWeight : originWeightType := CodingHitsSpec.originWeight
abbrev offOriginWeight : offOriginWeightType := CodingHitsSpec.offOriginWeight
abbrev rowWeight : rowWeightType := CodingHitsSpec.rowWeight

theorem memHitPrimes : memHitPrimesStatement := by
  intro H C₀ b d z h p
  classical
  simp [CodingHitsSpec.hitPrimes, CodingHitsSpec.eligiblePrimes]

theorem hitPrimesZero : hitPrimesZeroStatement := by
  intro H C₀ b d z
  classical
  ext p
  simp only [CodingHitsSpec.hitPrimes, CodingHitsSpec.originPrimes, Finset.mem_filter,
    zero_mul, Int.cast_zero, add_zero]

theorem hitWeightZero : hitWeightZeroStatement := by
  intro H C₀ D₀ b d z w
  change markAverage D₀ w (hitPrimes H C₀ b d z 0) =
    markAverage D₀ w (originPrimes H C₀ b z)
  exact congrArg (markAverage D₀ w) (hitPrimesZero H C₀ b d z)

theorem rowWeightSplit : rowWeightSplitStatement := by
  intro H C₀ D₀ b d z F w hF
  change (∏ h ∈ F, hitWeight H C₀ D₀ b d z h w) =
    originWeight H C₀ D₀ b z w * ∏ h ∈ F.erase 0, hitWeight H C₀ D₀ b d z h w
  calc
    _ = hitWeight H C₀ D₀ b d z 0 w * ∏ h ∈ F.erase 0, hitWeight H C₀ D₀ b d z h w :=
      (Finset.mul_prod_erase F (fun h => hitWeight H C₀ D₀ b d z h w) hF).symm
    _ = _ := congrArg (fun a => a * ∏ h ∈ F.erase 0, hitWeight H C₀ D₀ b d z h w)
      (hitWeightZero H C₀ D₀ b d z w)

end

end OrdinaryV89.CodingHits
