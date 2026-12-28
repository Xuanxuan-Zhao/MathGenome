import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmBounded
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C03_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.SpectralMeasure.NormalSpectral

open ExpandedFA.SpectralMeasure MeasureTheory Filter
open ExpandedFA.CStar.ContinuousNormalCalculus

namespace FourVolumeAnalysis.AN09
universe u

theorem projectionValuedSpectralTheorem : PVMSpec.projectionValuedSpectralTheorem.{u} := by
  intro H _ _ _ _ N hN
  obtain ⟨E, hE, huniq⟩ := NormalPVM.normal_spectral_theorem H N hN
  have hcoord := NormalPVM.continuousIntegral_coordinate E hE
  obtain ⟨hcalc, _, _, _, hnorm⟩ := boundedCalculus.2 E
  refine ⟨E, hE, huniq, hcoord, hcalc, ?_, E.diagonalMeasure_apply, ?_, ?_,
    NormalSpectral.spectral_commutation hN E hE⟩
  · intro Φ hi hc f
    have he := normal_calculus_unique _ N hN (NormalPVM.continuousIntegral E) Φ
      (NormalPVM.continuousIntegral_continuous E) hi.continuous hcoord hc
    exact DFunLike.congr_fun he f
  · intro f hf
    exact ⟨(hnorm f hf).2.2.1, (hnorm f hf).1,
      BorelNormSpectrum.spectrum_eq_essentialRange E hf⟩
  · intro a ha hb ht
    refine ⟨?_, boundedStrong E a ha hb⟩
    obtain ⟨g, ⟨hg, C, hC⟩, ⟨B, hB, hz, hlim⟩, _⟩ := boundedLimit E a ha hb ht
    refine ⟨Bᶜ.indicator g, ⟨hg.indicator hB.compl, max C 0, ?_⟩,
      B, hB, hz, ?_, ?_⟩
    · intro z
      by_cases h : z ∈ B
      · simp [h]
      · simpa [h] using (hC z).trans (le_max_left C 0)
    · intro z h
      simp [h]
    · intro z h
      simpa [h] using hlim z h

end FourVolumeAnalysis.AN09
