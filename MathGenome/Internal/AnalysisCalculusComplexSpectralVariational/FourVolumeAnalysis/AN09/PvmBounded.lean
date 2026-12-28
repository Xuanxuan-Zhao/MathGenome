import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmBounded
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PVM
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.SpectralMeasure.BorelNormSpectrum

noncomputable section
open ExpandedFA.SpectralMeasure MeasureTheory Filter
open ExpandedFA.SpectralMeasure.BorelNormSpectrum
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09
universe u v

theorem boundedCalculus : PVMSpec.boundedCalculus.{u,v} := by
  intro Ω H _ _ _ _
  refine ⟨source_realization, ?_⟩
  intro E
  refine ⟨borel_calculus E, integral_indicator_one E, E.diagonalMeasure_univ, ?_, ?_⟩
  · obtain ⟨μ, _, _, hμ, _, _, _, _, hv, _⟩ := functional_calculus E
    intro x y
    have he : μ y x = E.coefficientMeasure y x := by
      ext B hB
      exact (hμ y x B hB).trans (E.coefficientMeasure_apply y x B hB).symm
    rw [← he, mul_comm]
    exact hv y x
  intro f hf
  refine ⟨?_, fun h => (zero_space Ω H E f hf).1,
    E.spectralIntegral_norm_sq_integral f hf,
    fun x y => E.spectralIntegral_coefficient f hf y x, ?_⟩
  · obtain ⟨Φ, hΦ, hn⟩ := pvm_norm_spectrum Ω H E
    obtain ⟨_, _, _, _, _, μ, hμ, hc⟩ := hΦ
    have he : Φ f = E.spectralIntegral f := by
      ext y
      apply ext_inner_left ℂ
      intro x
      have hm : μ x y = E.coefficientMeasure x y := by
        ext B hB
        exact (hμ x y B hB).trans (E.coefficientMeasure_apply x y B hB).symm
      rw [hc f hf, hm, E.spectralIntegral_coefficient f hf]
    rw [← he]
    exact (hn f hf).1
  · rintro g hg ⟨B, hB, hz, he⟩
    exact integral_congr_of_null E hB hz hf hg he

theorem boundedStrong : PVMSpec.boundedStrong.{u,v} := by
  rintro Ω H _ _ _ _ E f hf ⟨C, hC⟩ g hg ⟨B, hB, hz, ht⟩ x
  have hb (n) : BM (f n) := ⟨hf n, C, hC n⟩
  have hn : E.diagonalMeasure x B = 0 := by
    rw [E.diagonalMeasure_apply x B hB, hz]
    simp
  obtain ⟨D, hD⟩ := hg.2
  have hi : Tendsto (fun n => ∫ s, ‖(f n - g) s‖ ^ 2 ∂E.diagonalMeasure x)
      atTop (nhds (∫ _ : Ω, (0 : ℝ) ∂E.diagonalMeasure x)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun n =>
        ((bounded_sub (hb n) hg).1.norm.pow_const 2).stronglyMeasurable.aestronglyMeasurable
    · refine ⟨(C + D) ^ 2, Eventually.of_forall fun n => Eventually.of_forall fun s => ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hC n s) (hD s))) 2
    · filter_upwards [ae_iff.mpr (show E.diagonalMeasure x {s | ¬ s ∉ B} = 0 by simpa using hn)]
        with s hs
      simpa using ((ht s hs).sub_const (g s)).norm.pow 2
  simp only [integral_zero] at hi
  have he (n) : (∫ s, ‖(f n - g) s‖ ^ 2 ∂E.diagonalMeasure x) =
      dist (E.spectralIntegral (f n) x) (E.spectralIntegral g x) ^ 2 := by
    rw [← E.spectralIntegral_norm_sq_integral _ (bounded_sub (hb n) hg),
      integral_sub E (hb n) hg, sub_apply, dist_eq_norm]
  simp only [he] at hi
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hi.sqrt

theorem boundedLimit : PVMSpec.boundedLimit.{u,v} := by
  classical
  rintro Ω H _ _ _ _ E f hf ⟨C, hC⟩ ⟨B, hB, hz, ht⟩
  let a (n : ℕ) := Bᶜ.indicator (f n)
  have ha (s : Ω) : ∃ z, Tendsto (fun n => a n s) atTop (nhds z) := by
    by_cases hs : s ∈ B
    · exact ⟨0, by simp [a, hs]⟩
    · simpa [a, hs] using ht s hs
  choose g h using ha
  have hg : Spec.IsBoundedMeasurable g := by
    refine ⟨measurable_of_tendsto_metrizable
      (fun n => (hf n).indicator hB.compl) (tendsto_pi_nhds.mpr h), max C 0, ?_⟩
    intro s
    apply le_of_tendsto (h s).norm
    refine Eventually.of_forall fun n => ?_
    by_cases hs : s ∈ B
    · simp [a, hs]
    · simpa [a, hs] using (hC n s).trans (le_max_left C 0)
  have he : pvmAE E (fun s => Tendsto (fun n => f n s) atTop (nhds (g s))) := by
    exact ⟨B, hB, hz, fun s hs => by simpa [a, hs] using h s⟩
  exact ⟨g, hg, he, boundedStrong E f hf ⟨C, hC⟩ g hg he⟩

end FourVolumeAnalysis.AN09
