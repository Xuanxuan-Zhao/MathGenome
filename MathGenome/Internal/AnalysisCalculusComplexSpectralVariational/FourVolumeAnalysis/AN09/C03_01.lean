import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.CStar.ContinuousNormalCalculus

namespace FourVolumeAnalysis.AN09

open ExpandedFA.CStar.ContinuousNormalCalculus

theorem continuousNormalCalculus : Specs.FourVolumeAnalysis.AN09.continuousNormalCalculus := by
  intro H _ _ _ _ N hN
  obtain ⟨Φ, hIso, hCoord, hRange, hMap⟩ := normal_calculus (H →L[ℂ] H) N hN
  refine ⟨Φ, hIso, hCoord, hRange, hMap, ?_⟩
  intro Ψ hΨ hΨN
  exact normal_calculus_unique (H →L[ℂ] H) N hN Ψ Φ hΨ.continuous hIso.continuous hΨN hCoord

end FourVolumeAnalysis.AN09
