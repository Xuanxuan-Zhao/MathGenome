import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.HardyRadial
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.BoundedHardy
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_06

open MeasureTheory Filter
open scoped Topology
namespace FourVolumeAnalysis.AN04.D01_06
open HardySpec

private theorem zeroNorm {p : ℝ} (hp : 0 < p) :
    boundaryNorm (ENNReal.ofReal p) (HardySpec.star 0) = ENNReal.ofReal (hpNorm p 0) := by
  have hr (r : ℝ) (t : HardySpec.Circle) : radial 0 r t = 0 := by
    simp [radial, HardySpec.extend, ExpandedFA.PartIV.HardyDiskSpec.zeroExtend]
  have hs : HardySpec.star 0 = 0 := by
    funext t
    have h : Tendsto (fun n => radial 0 (radius n) t) atTop (𝓝 0) := by
      simp only [hr]
      exact tendsto_const_nhds
    unfold HardySpec.star
    split
    · next e => exact tendsto_nhds_unique e.choose_spec h
    · rfl
  have hne : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1/2, by constructor <;> norm_num⟩⟩
  simp [hs, boundaryNorm, hpNorm, Mp, powerMean, hr, Real.zero_rpow hp.ne',
    Real.zero_rpow (show p⁻¹ ≠ 0 by positivity)]

theorem boundaryLimits : D01_06Spec.boundaryLimits := by
  refine ⟨?_, BoundedHardy.limits⟩
  intro p f hf
  by_cases hn : f = 0
  · subst f
    have hb : (0 : Disk → ℂ) ∈ HInf := ⟨hf.2.1, 0, fun z => by simp⟩
    obtain ⟨ha, _, _, hc⟩ := BoundedHardy.limits 0 hb
    exact ⟨ha, hc p hf.1, zeroNorm hf.1, fun h => (h rfl).elim⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, ha, hl⟩ := HardyPower.powerLimits hf hn
  obtain ⟨hc, he⟩ := HardyRadial.radialLimits hf hn
  exact ⟨ha.mono fun _ h => h.1, hc, he, fun _ => ⟨hl, ha.mono fun _ h => h.2.2.2⟩⟩

end FourVolumeAnalysis.AN04.D01_06
