import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.FejerKernel
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.FejerRecovery
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.TorusBasis
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.TorusNormalization
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.FourierSeries

/-! Fourier series, Parseval, and Fejér recovery on the product torus. -/

noncomputable section

namespace AN06.Fourier

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem fourierSeriesAtPeriod (T : ℝ) (d : ℕ) [Fact (0 < T)] :
    FourierSeriesSpec.FourierSeriesAtPeriod T d :=
  ⟨haar_isProbability T d, mode_formula T d, torusFourierBasis_exists T d,
    fun f => ⟨hasSum_torusFourierSeries T d f, hasSum_sq_torusFourierCoefficient T d f⟩,
    torusFourier_continuous_unique T d⟩

/-- Fourier expansion, Parseval, and Fejér recovery on the period-one torus. -/
theorem fourierSeries : FourierSeriesSpec.FourierSeries :=
  ⟨fejerKernel_mass, fun d _ =>
    ⟨fourierSeriesAtPeriod 1 d, fejerProduct_mass d, fejerConvolution_polynomial d,
      fejer_uniform d, fejer_lp d⟩⟩

/-- The positive-period Fourier series theorem with normalized fundamental-cube integration. -/
theorem fourierSeries_period : FourierSeriesSpec.PeriodFourierSeries := by
  intro T d _ _
  refine ⟨fourierSeriesAtPeriod T d,
    ⟨periodFejerProduct_mass T d, periodFejerConvolution_polynomial T d,
      periodFejer_uniform T d, periodFejer_lp T d⟩,
    ?_, rescale_measurePreserving T 1 d, rescale_coefficient T 1 d,
    torusQuotient_measurePreserving T d, integral_fundamentalCube T d⟩
  intro x
  change rescale T 1 d (fun j => (x j : AddCircle T)) =
    fun j => ((x j / T : ℝ) : AddCircle (1 : ℝ))
  simpa only [one_mul] using rescale_formula T 1 d x

end AN06.Fourier
