import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_12
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ViableInclusion
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.StrongInclusion

open Set Filter MeasureTheory
namespace FourVolumes.EQ02.D03_12

theorem viability : _root_.Specs.FourVolumes.EQ02.D03_12.viability :=
  viableInclusion

theorem invariance : _root_.Specs.FourVolumes.EQ02.D03_12.invariance :=
  @StrongInclusion.forward

theorem escapeExample : _root_.Specs.FourVolumes.EQ02.D03_12.escapeExample := by
  let F : ℝ → Set ℝ := fun _ => Icc 0 1
  have stationary (S : Set ℝ) (hs : 0 ∈ S) : InclusionPath S F univ (fun _ => 0) := by
    refine ⟨inferInstance, univ_nonempty, fun _ _ => hs, ?_, ?_⟩
    · intro a b _
      exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    · exact Eventually.of_forall fun t => ⟨0, ⟨le_rfl, zero_le_one⟩, hasDerivAt_const t 0⟩
  refine ⟨?_, stationary univ (mem_univ _), ?_, stationary {0} rfl, rfl,
    fun t ht => ht.ne'⟩
  · intro z hz
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    change z = 0 at hz
    simp [hz, Metric.infDist_singleton, liminf_const]
  · refine ⟨inferInstance, univ_nonempty, fun _ _ => mem_univ _, ?_, ?_⟩
    · intro a b _
      exact LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    · exact Eventually.of_forall fun t => ⟨1, ⟨zero_le_one, le_rfl⟩, hasDerivAt_id t⟩

end FourVolumes.EQ02.D03_12
