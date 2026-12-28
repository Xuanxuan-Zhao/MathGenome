import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BeltramiFixedPoint
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.MultiplierNorm
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

open MeasureTheory
open scoped NNReal ENNReal

namespace FourVolumeAnalysis.AN04

theorem beltrami_fixedPoint (μ : ℂ → ℂ) (R : ℝ) (hm : AEMeasurable μ volume)
    (hs : ∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : ℂ) R → μ z = 0)
    (hk : eLpNorm μ ⊤ volume < 1) :
    ∃ h : PlaneL2, (∀ᵐ z ∂volume, h z = μ z * (1 + beurling h z)) ∧
      (∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : ℂ) R → h z = 0) ∧
      ∀ g : PlaneL2, (∀ᵐ z ∂volume, g z = μ z * (1 + beurling g z)) → g = h := by
  have ht := hk.trans ENNReal.one_lt_top
  have hinfty : MemLp μ ⊤ volume := ht
  let k := (eLpNorm μ ⊤ volume).toNNReal
  have hk' : k < 1 := by
    apply ENNReal.coe_lt_coe.mp
    simpa only [k, ENNReal.coe_toNNReal ht.ne, ENNReal.coe_one] using hk
  have hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ (k : ℝ) := by
    filter_upwards [ae_le_eLpNormEssSup (f := μ) (μ := volume)] with z hz
    change ‖μ z‖₊ ≤ k
    apply ENNReal.coe_le_coe.mp
    rw [show (k : ℝ≥0∞) = eLpNorm μ ⊤ volume from ENNReal.coe_toNNReal ht.ne]
    exact hz.trans eLpNormEssSup_le_eLpNorm_top
  have h₂ : MemLp μ 2 volume := by
    have hf := (isCompact_closedBall (0 : ℂ) R).measure_lt_top (μ := volume)
    apply (memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet (1 : ℂ)
      (.inr hf.ne)).of_le hm.aestronglyMeasurable
    filter_upwards [hs, hb] with z hz hle
    by_cases h : z ∈ Metric.closedBall (0 : ℂ) R
    · rw [Set.indicator_of_mem h, norm_one]
      exact hle.trans (NNReal.coe_le_coe.mpr hk'.le)
    · simp [hz h]
  have hF (x : PlaneL2) : MemLp (μ + μ * ⇑(beurling x)) 2 volume :=
    h₂.add (hinfty.mul (Lp.memLp _))
  let F : PlaneL2 → PlaneL2 := fun x => (hF x).toLp _
  have evalF (x : PlaneL2) : ∀ᵐ z ∂volume, F x z = μ z * (1 + beurling x z) := by
    filter_upwards [(hF x).coeFn_toLp] with z hz
    simpa only [F, Pi.add_apply, Pi.mul_apply, mul_add, mul_one] using hz
  have hc : ContractingWith k F := by
    refine ⟨hk', lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    have hsub : beurling (x - y) = beurling x - beurling y := by
      rw [eq_sub_iff_add_eq, ← beurling_add, sub_add_cancel]
    rw [dist_eq_norm, dist_eq_norm, ← norm_beurling (x - y), hsub]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (F x) (F y), Lp.coeFn_sub (beurling x) (beurling y),
      evalF x, evalF y, hb] with z hf hg hx hy hz
    simp only [hf, hg, Pi.sub_apply, hx, hy, ← mul_sub, add_sub_add_left_eq_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  let h := ContractingWith.fixedPoint F hc
  have he : ∀ᵐ z ∂volume, h z = μ z * (1 + beurling h z) := by
    have hh : F h = h := hc.fixedPoint_isFixedPt
    simpa only [hh] using evalF h
  refine ⟨h, he, ?_, ?_⟩
  · filter_upwards [he, hs] with z hz hs' using fun ho => by rw [hz, hs' ho, zero_mul]
  · intro g hg
    apply hc.fixedPoint_unique
    exact Lp.ext (Filter.EventuallyEq.trans (evalF g) (Filter.EventuallyEq.symm hg))

end FourVolumeAnalysis.AN04
