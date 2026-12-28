import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.SemigroupGrowthAndGenerator

open Filter Topology ExpandedFA.Semigroups
open scoped NNReal

namespace FourVolumeAnalysis.AN09

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

def IsC0Family (F : ℝ≥0 → X →L[𝕜] X) : Prop := SemigroupSpec.IsC0Family F

theorem c0Semigroup_iff (F : ℝ≥0 → X →L[𝕜] X) :
    IsC0Family F ↔ ∃ T : C0Semigroup 𝕜 X, T.operators = F := by
  constructor
  · rintro ⟨h0, hadd, hc⟩
    refine ⟨⟨F, h0, hadd, ?_⟩, rfl⟩
    intro x
    have h := ((hc x).comp continuous_real_toNNReal).continuousAt (x := 0)
    simpa only [Function.comp, Real.toNNReal_zero, h0,
      ContinuousLinearMap.id_apply] using! h.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  · rintro ⟨T, rfl⟩
    exact ⟨T.at_zero, T.add_time, SemigroupGrowthAndGenerator.strong_continuity T⟩

theorem generator_right_limit : SemigroupSpec.generatorLaws := by
  intro 𝕜 X _ _ _ _ T
  exact ⟨fun _ => Iff.rfl, generator_has_limit T⟩

end FourVolumeAnalysis.AN09
