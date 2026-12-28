import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C01_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C01_03
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.HolomorphicLimits

namespace FourVolumeAnalysis.AN04.C01_06
open Metric D12Complex
open Specs.FourVolumeAnalysis.AN04.C01_06

theorem compactCauchyBound : compactCauchyBound_type := by
  intro Ω K δ f hne hK hδ hsub hf n
  have hc : ContinuousOn f (cthickening δ K) :=
    fun z hz => (hf.2 z (hsub hz)).continuousAt.continuousWithinAt
  have hbdd : BddAbove ((fun z => ‖f z‖) '' cthickening δ K) :=
    (hK.cthickening.image_of_continuousOn hc.norm).bddAbove
  apply csSup_le (hne.image _)
  rintro _ ⟨a, ha, rfl⟩
  have hdisk := closedBall_subset_cthickening ha δ
  obtain ⟨b, hb, _, hest⟩ := C01_03.cauchyEstimate a δ Ω f hδ hf (hdisk.trans hsub)
  apply (hest n).trans
  exact mul_le_mul_of_nonneg_left
    (le_csSup hbdd ⟨b, hdisk (sphere_subset_closedBall hb), rfl⟩) (by positivity)

theorem holomorphicLimit : holomorphicLimit_type := by
  intro Ω F f hΩ hF hlim
  exact ⟨HolomorphicLimits.holomorphic_limit Ω F f hΩ hF hlim,
    HolomorphicLimits.iteratedDeriv_locallyUniform_limit Ω F f hΩ hF hlim⟩

end FourVolumeAnalysis.AN04.C01_06
