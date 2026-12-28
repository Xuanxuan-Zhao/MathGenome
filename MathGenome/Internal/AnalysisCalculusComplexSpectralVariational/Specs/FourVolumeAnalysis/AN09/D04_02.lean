import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealDefs

namespace FourVolumeAnalysis.AN09.Specs

/-- Product singular values, with the power sums in the extended nonnegative reals. -/
def productSingularValues : Prop :=
  ∀ {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (A : K →L[ℂ] L) (B : H →L[ℂ] K), IsCompactOperator A → IsCompactOperator B →
    (∀ k : ℕ, 1 ≤ k →
      ∏ i ∈ Finset.range k, singularSeqValue (A.comp B) i ≤
        ∏ i ∈ Finset.range k, singularSeqValue A i * singularSeqValue B i) ∧
    (∀ r : ℝ, 0 < r → singularPowerSumValue r (A.comp B) ≤
      ∑' i, ENNReal.ofReal ((singularSeqValue A i * singularSeqValue B i) ^ r))

end FourVolumeAnalysis.AN09.Specs
