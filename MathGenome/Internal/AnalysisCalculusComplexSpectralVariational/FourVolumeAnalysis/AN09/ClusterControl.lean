import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C01_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ClusterControl
import Mathlib.Tactic.Linarith

open Filter Topology

namespace FourVolumeAnalysis.AN09

private theorem neumannEstimate {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (T V : A) {z : ℂ} (hz : z ∈ resolventSet ℂ T)
    {M : ℝ} (hm : ‖resolvent T z‖ ≤ M) (hv : M * ‖V‖ < 1) :
    z ∈ resolventSet ℂ (T + V) ∧
    ‖resolvent (T + V) z - resolvent T z‖ ≤ M ^ 2 * ‖V‖ / (1 - M * ‖V‖) := by
  have h := (resolventLaws T z hz).2
  have hb : ‖resolvent T z * V‖ ≤ M * ‖V‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  have hu : z ∈ resolventSet ℂ (T + V) := by
    rw [spectrum.mem_resolventSet_iff, ← sub_sub]
    have e : algebraMap ℂ A z - T - V =
        (algebraMap ℂ A z - T) * (1 - resolvent T z * V) := by
      rw [mul_sub, mul_one, ← mul_assoc, (resolventLaws T z hz).1, one_mul]
    rw [e]
    exact (spectrum.mem_resolventSet_iff.mp hz).mul
      (isUnit_one_sub_of_norm_lt_one (hb.trans_lt hv))
  refine ⟨hu, ?_⟩
  have hd : resolvent (T + V) z - resolvent T z =
      resolvent T z * V * resolvent (T + V) z := by
    calc
      _ = resolvent T z * ((algebraMap ℂ A z - T) - (algebraMap ℂ A z - (T + V))) *
          resolvent (T + V) z := by
        rw [mul_sub, sub_mul, h, one_mul, mul_assoc, (resolventLaws _ z hu).1, mul_one]
      _ = _ := by rw [← sub_sub, sub_sub_cancel]
  have ht : ‖resolvent (T + V) z‖ ≤ ‖resolvent (T + V) z - resolvent T z‖ + M := by
    simpa only [sub_add_cancel] using
      (norm_add_le (resolvent (T + V) z - resolvent T z) (resolvent T z)).trans
        (add_le_add_right hm _)
  have he : ‖resolvent (T + V) z - resolvent T z‖ ≤
      M * ‖V‖ * (‖resolvent (T + V) z - resolvent T z‖ + M) := by
    conv_lhs => rw [hd]
    exact (norm_mul_le _ _).trans (mul_le_mul hb ht (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans hm) (norm_nonneg _)))
  apply (le_div_iff₀ (sub_pos.mpr hv)).2
  linarith only [he]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem compactResolventBound (T : X →L[ℂ] X) (F : Set ℂ) (hc : IsCompact F)
    (hs : F ⊆ resolventSet ℂ T) :
    let M := sSup ((fun z : ℂ => ‖resolvent T z‖) '' F)
    ∀ V : X →L[ℂ] X, M * ‖V‖ < 1 → ∀ z ∈ F,
      z ∈ resolventSet ℂ (T + V) ∧
      ‖resolvent (T + V) z - resolvent T z‖ ≤ M ^ 2 * ‖V‖ / (1 - M * ‖V‖) := by
  intro M V hv z hz
  have hcont : ContinuousOn (resolvent T) F := fun _ h =>
    (spectrum.hasDerivAt_resolvent_const_left (hs h)).continuousAt.continuousWithinAt
  exact neumannEstimate T V (hs hz)
    (le_csSup (hc.image_of_continuousOn hcont.norm).bddAbove ⟨z, hz, rfl⟩) hv

theorem compactResolventStability (T : X →L[ℂ] X) (F : Set ℂ) (hc : IsCompact F)
    (hs : F ⊆ resolventSet ℂ T) :
    (∀ᶠ V in 𝓝 (0 : X →L[ℂ] X), F ⊆ resolventSet ℂ (T + V)) ∧
    TendstoUniformlyOn (fun V : X →L[ℂ] X => resolvent (T + V))
      (resolvent T) (𝓝 0) F := by
  rcases F.eq_empty_or_nonempty with rfl | _
  · simp [Metric.tendstoUniformlyOn_iff]
  let M := sSup ((fun z : ℂ => ‖resolvent T z‖) '' F)
  have hn : Tendsto (fun V : X →L[ℂ] X => ‖V‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : X →L[ℂ] X))
  have hm : Tendsto (fun V : X →L[ℂ] X => M * ‖V‖) (𝓝 0) (𝓝 0) := by
    simpa using hn.const_mul M
  have small := hm.eventually (gt_mem_nhds zero_lt_one)
  constructor
  · filter_upwards [small] with V hv
    exact fun z hz => (compactResolventBound T F hc hs V hv z hz).1
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun V : X →L[ℂ] X => M ^ 2 * ‖V‖ / (1 - M * ‖V‖))
      (𝓝 0) (𝓝 0) := by
    simpa using! (hn.const_mul (M ^ 2)).div (hm.const_sub 1) (by simp)
  filter_upwards [small, ht.eventually (gt_mem_nhds hε)] with V hv he
  intro z hz
  rw [dist_comm, dist_eq_norm]
  exact (compactResolventBound T F hc hs V hv z hz).2.trans_lt he

theorem spectrumEventuallySubset (T : X →L[ℂ] X) (U : Set ℂ) (ho : IsOpen U)
    (hs : spectrum ℂ T ⊆ U) :
    ∀ᶠ V in 𝓝 (0 : X →L[ℂ] X), spectrum ℂ (T + V) ⊆ U := by
  have ht : Tendsto (fun V => T + V) (𝓝 0) (𝓝 T) := by
    simpa using! (continuous_const.add continuous_id : Continuous
      (fun V : X →L[ℂ] X => T + V)).tendsto 0
  exact ht.eventually ((upperHemicontinuous_spectrum ℂ (X →L[ℂ] X)).forall_isOpen T U ho hs)

end FourVolumeAnalysis.AN09
