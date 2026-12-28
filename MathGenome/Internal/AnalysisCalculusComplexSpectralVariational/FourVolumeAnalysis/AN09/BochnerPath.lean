import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.BochnerPath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open MeasureTheory Set

namespace FourVolumeAnalysis.AN09

theorem bochnerPath {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} {v : ℝ → H} (hv : MemLp v 2 (volume.restrict (uIcc a b))) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∫ t in a..x, v t) a b ∧
    ∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt (fun y ↦ ∫ t in a..y, v t) (v x) x := by
  let _ : IsFiniteMeasure (volume.restrict (uIcc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_uIcc.measure_lt_top⟩
  have hi : IntegrableOn v (uIcc a b) := hv.integrable (by norm_num)
  have h : IntervalIntegrable v volume a b :=
    intervalIntegrable_iff.mpr (hi.mono_set uIoc_subset_uIcc)
  constructor
  · have hs := h.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    rw [absolutelyContinuousOnInterval_iff] at hs ⊢
    intro ε hε
    obtain ⟨δ, hδ, hsum⟩ := hs ε hε
    refine ⟨δ, hδ, fun E hE hlen ↦ lt_of_le_of_lt ?_ (hsum E hE hlen)⟩
    apply Finset.sum_le_sum
    intro i hi'
    obtain ⟨hx, hy⟩ := hE.1 i hi'
    have h₁ := h.mono_set (uIcc_subset_Icc left_mem_uIcc hx)
    have h₂ := h.mono_set (uIcc_subset_Icc left_mem_uIcc hy)
    rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left h₁ h₂,
      intervalIntegral.integral_interval_sub_left h₁.norm h₂.norm]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  · rw [ae_restrict_iff' measurableSet_uIcc]
    filter_upwards [h.ae_hasDerivAt_integral] with x hx hxab
    exact hx hxab a left_mem_uIcc

end FourVolumeAnalysis.AN09
