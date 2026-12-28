import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.SmoothDuhamel
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.MildBounds

open Set ExpandedFA.Semigroups C0SemigroupSpec InhomogeneousEvolution
open scoped NNReal Interval

namespace FourVolumeAnalysis.AN09

theorem duhamel_convolution_derivative : SmoothDuhamelSpec.convolutionDerivative := by
  intro 𝕜 X _ _ _ _ T b hb f I hf t ht
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  -- The extension agrees with the original integrand on each integration interval.
  have he (r : ℝ) (hr : r ∈ I) :
      (∫ s in (0 : ℝ)..r, T.operators (r - s).toNNReal (f s)) =
        extendedConvolution T b b f r := by
    rw [extendedConvolution_eq T b b hf.continuousOn hr]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr.1] at hs
    exact congrArg (T.operators (r - s).toNNReal)
      (extendForcing_eq b f ⟨hs.1, hs.2.trans hr.2⟩).symm
  have hd := extendedConvolution_hasDerivAt T b b hf hb le_rfl ht
  exact hd.hasDerivWithinAt.congr he (he t ht)

theorem smooth_duhamel : SmoothDuhamelSpec.classical := by
  intro 𝕜 X _ _ _ _ T b hb x f I u hf
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  obtain ⟨h0, h, hc, hd, _⟩ := classical_existence T b x f hf
  have hu : ContDiffOn ℝ 1 u I := hc
  have hi : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hb
  have e (t : I) : generatorValue T ⟨u t, h t⟩ = derivWithin u I t - f t := by
    apply eq_sub_iff_add_eq.mpr
    exact ((hd t).derivWithin (hi t t.property)).symm
  refine ⟨⟨hb, h0, hu, fun t ht => ⟨h ⟨t, ht⟩, hd ⟨t, ht⟩⟩⟩, h, e, ?_⟩
  -- Use the two continuous coordinates in the Euclidean product graph.
  have ha : Continuous (fun t : I => generatorValue T ⟨u t, h t⟩) := by
    simp only [e]
    exact ((hu.derivWithin (m := 0) hi (by simp)).continuousOn.sub hf.continuousOn).domRestrict
  exact ((WithLp.prod_continuous_toLp 2 X X).comp
    (hu.continuousOn.domRestrict.prodMk ha)).subtype_mk (fun t =>
      (generatorValue T).mem_graph ⟨u t, h t⟩)

end FourVolumeAnalysis.AN09
