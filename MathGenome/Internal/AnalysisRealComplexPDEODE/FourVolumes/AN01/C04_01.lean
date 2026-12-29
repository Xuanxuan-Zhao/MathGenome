import MathGenome.SingleVariableAnalysis.MeanValues
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C04_01

open Set

namespace FourVolumes.AN01

/-- Rolle's theorem on a nondegenerate real interval (AN01-C04-01). -/
theorem rolle (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) (he : f a = f b) :
    ∃ c ∈ Ioo a b, deriv f c = 0 :=
  SingleVariableAnalysis.rolle_deriv f a b hab hf hd he

end FourVolumes.AN01
