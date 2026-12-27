import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C05_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Averages
import MathGenome.Internal.RealAnalysis.D11.Ch13.MaximalWeak11
import MathGenome.Internal.RealAnalysis.D11.Ch13.LebesgueDifferentiation
import MathGenome.Internal.RealAnalysis.D11.Ch13.DensityPoints

open MeasureTheory
universe u
namespace JointAnalysis.AN03.C05_04
open D11.Ch13.MaximalWeak11 D11.Ch13.LebesgueDifferentiation

theorem weak_type : Specs.JointAnalysis.AN03.C05_04.weak_type := by
  intro d hd 𝕜 _ _ _ f hm hi
  have hf := locallyIntegrable_of_integrable f hm hi
  exact ⟨hf, maximal_weak11 f hf hi⟩

theorem differentiation : Specs.JointAnalysis.AN03.C05_04.differentiation := by
  intro d hd 𝕜 _ _ _ f hf
  exact ae_lebesguePoint f hf

theorem containing_balls : Specs.JointAnalysis.AN03.C05_04.containing_balls.{u} := by
  intro d hd 𝕜 _ _ _ f hf x hx ι l z r hdiam hmem
  have hr := radii_tendsto_of_diam_tendsto z r hdiam hmem
  exact (containing_balls_tendsto f hf hx z r hr hmem).1

theorem density : Specs.JointAnalysis.AN03.C05_04.density := by
  intro d hd A hA
  obtain ⟨N, _, hnull, h⟩ := D11.Ch13.DensityPoints.density_points A hA
  apply ae_iff.mpr
  refine measure_mono_null (fun x hx => ?_) hnull
  by_contra hn
  apply hx
  by_cases ha : x ∈ A
  · rw [Set.indicator_of_mem ha]
    exact (h x hn).1 ha
  · rw [Set.indicator_of_notMem ha]
    exact (h x hn).2 ha

end JointAnalysis.AN03.C05_04
