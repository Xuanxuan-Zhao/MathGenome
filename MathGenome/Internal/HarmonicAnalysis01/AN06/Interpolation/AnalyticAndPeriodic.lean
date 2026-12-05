import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.AnalyticAndPeriodic
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.AnalyticFamilies
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.PeriodicHausdorffYoung

universe u v

namespace AN06.Interpolation

/-- Analytic-family interpolation and sharp periodic Hausdorff–Young. -/
theorem analytic_and_periodic : Specs.AN06.Interpolation.AnalyticAndPeriodic.{u, v} :=
  ⟨analytic_family_interpolation, ⟨Fourier.periodicHausdorffYoung,
    Fourier.periodicHausdorffYoung_sharp⟩⟩

end AN06.Interpolation
