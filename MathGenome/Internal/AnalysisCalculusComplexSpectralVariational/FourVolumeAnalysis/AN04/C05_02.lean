import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C05_02
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch16.MittagLeffler

namespace FourVolumeAnalysis.AN04

open D12Complex.MittagLeffler

theorem mittagLeffler : Specs.FourVolumeAnalysis.AN04.mittagLeffler_type := by
  intro Ω A hΩ hA p
  refine ⟨mittag_leffler_exists Ω A hΩ hA p, ?_⟩
  intro F hF
  exact ⟨fun a => solution_pole_iff Ω A p F hF a (hA.1 a.property),
    fun G => solution_affine Ω A p F G hA.1 hF⟩

end FourVolumeAnalysis.AN04
