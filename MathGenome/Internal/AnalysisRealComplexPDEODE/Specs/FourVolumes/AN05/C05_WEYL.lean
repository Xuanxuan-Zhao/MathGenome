import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Mollify
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo

open MeasureTheory TopologicalSpace
namespace FourVolumes.AN05.Expected

def distributionalHolomorphicity : Prop :=
  ∀ {n : ℕ} {U : Opens (Cn n)} (T : ScalarDistribution U ℂ),
    (∀ j, distZBar j T = 0) →
    ∃ f : Cn n → ℂ, HolomorphicOn f U ∧
      ∃ hf : LocallyIntegrableOn f U (lebesgueVolume n), T = regularDistribution U f hf

end FourVolumes.AN05.Expected
