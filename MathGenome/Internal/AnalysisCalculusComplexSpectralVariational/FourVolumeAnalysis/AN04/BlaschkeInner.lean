import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BlaschkeInner
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.BlaschkeZeros
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.H2Limits
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.BlaschkeProducts

open MeasureTheory
open ExpandedFA.PartIV.BlaschkeProducts

namespace FourVolumeAnalysis.AN04.BlaschkeInner
open HardySpec BlaschkeZerosSpec

theorem innerProductLimits : BlaschkeInnerSpec.innerProductLimits := by
  intro p f hf hne
  obtain ⟨b, hb, he⟩ := family_inner (Occurrence f) (@point f)
    (fun j => j.1.property.1) (BlaschkeZeros.blaschke hf hne)
  change Set.EqOn _ (B f) disk at he
  refine ⟨fun z hz => ?_, b, hb, he, ?_⟩
  · rw [← he hz]
    exact inner_bound b hb z hz
  · have hl := H2Limits.boundary_limits (fun z : Disk => B f z) b
      (fun z => (he z.property).symm)
    filter_upwards [hl, hb.2] with t ht hm
    exact ⟨ht.1, ht.1 ▸ ht.2, hm⟩

end FourVolumeAnalysis.AN04.BlaschkeInner
