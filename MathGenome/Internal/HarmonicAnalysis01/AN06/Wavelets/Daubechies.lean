import MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.DaubechiesSpaces
import MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.MultiresolutionBasis
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.Daubechies
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.DaubechiesFilterBank
open MeasureTheory

namespace AN06.Wavelets.Daubechies

open _root_.Specs.AN06.Wavelets.Daubechies

open private coe_scalingL2 from MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.DaubechiesSpaces

/-- The Daubechies system assembled from the scaling construction and the
complementary wavelet's regularity, moments, and detail-space basis. -/
theorem compactly_supported_daubechies_conditional
    (waveletProperties : waveletPropertiesType)
    (waveletMoments : waveletMomentsType)
    (waveletBasis : waveletBasisType) :
    compactlySupportedDaubechiesType := by
  obtain ⟨φ, hφ⟩ := scaling_exists
  obtain ⟨hψContinuous, hψSupport, hψRefinement⟩ := waveletProperties φ hφ
  obtain ⟨hψIntegrable, hxψIntegrable, hψZero, hxψZero⟩ := waveletMoments φ hφ
  have hMra := scaling_multiresolution φ hφ
  have hDetail := waveletBasis φ hφ
  have hψAE :
      (_root_.Specs.AN06.Wavelets.Daubechies.waveletL2 φ hφ : ℝ → ℂ) =ᵐ[volume]
        fun x => (_root_.Specs.AN06.Wavelets.Daubechies.wavelet φ x : ℂ) :=
    MemLp.coeFn_toLp _
  refine ⟨φ, hφ, coe_scalingL2 hφ, hψAE, hψContinuous, hψSupport, ?_, hMra, hDetail,
    hψIntegrable, hxψIntegrable, hψZero, hxψZero, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, hφRefinement, _⟩ := hφ
    exact fun t => ⟨hφRefinement t, hψRefinement t⟩
  · exact exists_wavelet_hilbertBasis _ _ _ hMra hDetail

end AN06.Wavelets.Daubechies

theorem _root_.«AN06».«Wavelets».«Daubechies».«compactly_supported_daubechies» : _root_.«Specs».«AN06».«Wavelets».«Daubechies».«compactlySupportedDaubechiesType» :=
  @_root_.«AN06».«Wavelets».«Daubechies».«compactly_supported_daubechies_conditional» (@_root_.«AN06».«Wavelets».«Daubechies».«wavelet_properties») (@_root_.«AN06».«Wavelets».«Daubechies».«wavelet_moments») (@_root_.«AN06».«Wavelets».«Daubechies».«wavelet_basis»)
