import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D04_01

namespace FourVolumeAnalysis.AN09.Specs

/-- Uniform Schatten bounds on all finite-dimensional domain compressions. -/
def idealCompactness : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (B : H →L[ℂ] K) (q C : ℝ), 1 ≤ q → 0 ≤ C →
    (∀ (E : Submodule ℂ H) [FiniteDimensional ℂ E],
      schattenNormValue q (B.comp E.starProjection) ≤ C) →
    MemSchattenValue q B ∧ schattenNormValue q B ≤ C

end FourVolumeAnalysis.AN09.Specs
