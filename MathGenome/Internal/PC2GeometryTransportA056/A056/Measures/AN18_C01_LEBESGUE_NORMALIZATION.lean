import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HausdorffData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OpenBallVolumes
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.EuclideanHausdorffNormalization

open MeasureTheory
namespace A056

theorem H_eq_euclideanVolume (d : ℕ) : H (X := E d) d = euclideanVolume d := by
  have h : c d = euclideanVolume d (Metric.ball 0 (1 / 2 : ℝ)) := by
    rw [c_natCast, ← lebesgueVolume_apply, lebesgueVolume_ball _ (by norm_num),
      one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
      div_eq_mul_inv, ENNReal.inv_pow]
  rw [H, h]
  exact ExpandedFA.EuclideanHausdorff.normalization d

theorem H_eq_lebesgueVolume {d : ℕ} (s : Set (E d)) : H d s = lebesgueVolume d s := by
  rw [H_eq_euclideanVolume, lebesgueVolume_apply]

theorem H_affineIsometry_image {d n : ℕ} (f : E d →ᵃⁱ[ℝ] E n) (s : Set (E d)) :
    H d (f '' s) = lebesgueVolume d s := by
  rw [← H_eq_lebesgueVolume, H, H, Measure.smul_apply, Measure.smul_apply,
    f.isometry.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d))]

theorem H_eq_planeVolume {d n : ℕ} (f : E d →ᵃⁱ[ℝ] E n) (s : Set (E n))
    (hs : s ⊆ Set.range f) : H d s = planeVolume f s := by
  have h := H_affineIsometry_image f (f ⁻¹' s)
  rw [Set.image_preimage_eq_of_subset hs, lebesgueVolume_apply] at h
  exact h.trans (planeVolume_apply f s).symm

end A056
