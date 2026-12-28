import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.NormalizedBall
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D03_02

namespace FourVolumeAnalysis.AN02

theorem residualAndLinearization : Expected.residualAndLinearization := by
  intro X Y _ _ _ _ _ _ A F a r q _hr h G hG
  rintro _ ⟨z, hz, rfl⟩
  rw [hG.1 hz]
  have hp : 0 < 1 - q := sub_pos.mpr h.2.1
  have residual (b : X) (hb : b ∈ Metric.closedBall a r)
      (x : X) (hx : x ∈ Metric.closedBall a r) :
      ‖x - b‖ ≤ ‖A.symm (F x - F b)‖ / (1 - q) := by
    rw [le_div_iff₀ hp, mul_comm]
    exact (h.bounds x hx b hb).1
  refine ⟨residual z hz, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [hG.1 hu, norm_sub_rev, div_mul_eq_mul_div, mul_div_assoc]
    exact (h.2.2 z hz u hu).trans (mul_le_mul_of_nonneg_left (residual u hu z hz) h.1)
  · intro x hx v δ hv
    apply (residual z hz x hx).trans
    apply div_le_div_of_nonneg_right _ hp.le
    apply sub_le_iff_le_add'.mp
    apply (norm_sub_norm_le _ _).trans
    rw [norm_sub_rev, ← map_sub, sub_sub_sub_cancel_right]
    exact hv

end FourVolumeAnalysis.AN02
