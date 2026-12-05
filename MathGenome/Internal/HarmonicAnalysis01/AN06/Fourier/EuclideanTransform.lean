import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.EuclideanTransform
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.L1Fourier
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Plancherel
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.SchwartzFourier

namespace AN06.Fourier

/-- Fourier inversion, Plancherel, and the Schwartz Fourier rules on Euclidean space. -/
theorem euclidean_fourier_inversion_plancherel :
    Specs.AN06.Fourier.euclideanFourierInversionPlancherelType := by
  intro d hd
  obtain ⟨hforward, hinverse⟩ := schwartz_fourier_automorphism d
  exact
    ⟨⟨(schwartzFourier d).continuous, (schwartzFourier d).symm.continuous, hforward, hinverse,
        schwartz_fourier_inversion (d := d), schwartz_fourier_square (d := d)⟩,
      riemann_lebesgue hd, l1_inversion hd,
      ⟨Plancherel.schwartz_extension hd, Plancherel.inner_preservation hd,
        Plancherel.uniqueness hd, Plancherel.integral_compatibility hd,
        Plancherel.inverse_integral_compatibility hd⟩,
      ⟨schwartz_fourier_partial (d := d), schwartz_fourier_coordinate (d := d),
        schwartz_fourier_convolution (d := d)⟩⟩

end AN06.Fourier
