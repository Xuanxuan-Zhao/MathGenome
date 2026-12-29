import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.PowerBounds

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def powerSeriesRadiusAndCalculus : Prop :=
  powerSeries_center ∧ powerSeries_interior_absolute ∧ powerSeries_exterior_diverges ∧
  powerSeries_uniform ∧ formalDerivative_uniform ∧
  ∀ a : ℕ → ℝ,
    realPowerSeriesRadius (fun n => (n + 1 : ℝ) * a (n + 1)) = realPowerSeriesRadius a ∧
    realPowerSeriesRadius (realPrimitiveCoefficients a) = realPowerSeriesRadius a ∧
    ∀ c : ℝ, 0 < realPowerSeriesRadius a →
      ∃ f g : ℝ → ℝ,
        (∀ x, ENNReal.ofReal |x-c| < realPowerSeriesRadius a →
          RealPowerSeriesHasSum a c x (f x)) ∧
        (∀ (k : ℕ) (x : ℝ), ENNReal.ofReal |x-c| < realPowerSeriesRadius a →
          RealSeriesHasSum (realFormalDerivativeTerm a c k x) (iteratedDeriv k f x) ∧
          HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x) ∧
        g c = 0 ∧
        (∀ x, ENNReal.ofReal |x-c| < realPowerSeriesRadius a →
          RealSeriesHasSum (fun n => a n * (x-c)^(n+1) / (n+1 : ℝ)) (g x) ∧
          HasDerivAt g (f x) x) ∧
        ∀ G : ℝ → ℝ, G c = 0 →
          (∀ x, ENNReal.ofReal |x-c| < realPowerSeriesRadius a → HasDerivAt G (f x) x) →
          ∀ x, ENNReal.ofReal |x-c| < realPowerSeriesRadius a → G x = g x

end Specs.FourVolumes.AN01
