import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Series

open Filter Topology FourVolumes.EQ01.Series.Spec
namespace FourVolumes.EQ01.D01_08.Spec

def noAnalyticHeatType : Prop :=
  ∀ {K : Type} [RCLike K] (u : (Option (Fin 1) → K) → K),
    partialAt none u =ᶠ[𝓝 0] partialAt (some 0) (partialAt (some 0) u) →
    (∀ᶠ x : K in 𝓝 0, u (Pi.single (some 0) x) = 1 / (1 + x ^ 2)) →
    ¬ AnalyticGerm 0 u

end FourVolumes.EQ01.D01_08.Spec
