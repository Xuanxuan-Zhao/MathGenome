import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.MildBounds
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Mild
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.InhomogeneousEvolution

open Set MeasureTheory ExpandedFA.Semigroups InhomogeneousEvolutionSpec InhomogeneousEvolution
open scoped NNReal Interval

namespace FourVolumeAnalysis.AN09

theorem mild_existence : MildBoundsSpec.existence := by
  intro 𝕜 X _ _ _ _ T b hb x f hf
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  obtain ⟨hi, hc, h0, _, _⟩ := mild_well_posedness T b x f hf
  refine ⟨hi, convolution_continuousOn T b hf, ⟨hb, hf, hc, fun _ _ => rfl⟩, h0, ?_⟩
  intro g hfg t ht
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_imp_of_ae_restrict hfg] with s hs
  intro hst
  rw [uIoc_of_le ht.1] at hst
  exact congrArg (T.operators (t - s).toNNReal) (hs ⟨hst.1.le, hst.2.trans ht.2⟩)

theorem mild_stability : MildBoundsSpec.stability := by
  intro 𝕜 X _ _ _ _ T b x y f g u v hu hv
  obtain ⟨_, hf, _, eu⟩ := hu
  obtain ⟨_, hg, _, ev⟩ := hv
  have h := (mild_well_posedness T b x f hf).2.2.2.2 y g hg
  suffices he : supNorm b (fun t => u t - v t) =
      supNorm b (fun t => solution T x f t - solution T y g t) by
    exact he.le.trans h
  apply congrArg sSup
  apply Set.image_congr
  intro t ht
  exact congrArg norm (congrArg₂ (· - ·) (eu ht) (ev ht))

end FourVolumeAnalysis.AN09
