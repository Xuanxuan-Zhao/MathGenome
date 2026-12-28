import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D05_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.LowerGrowth
import Mathlib.Analysis.Calculus.MeanValue

namespace FourVolumeAnalysis.AN04.D05_03
open Set D12Complex

private lemma koebeDeriv {K : Type*} [NontriviallyNormedField K] {z : K}
    (hz : 1 - z ≠ 0) :
    HasDerivAt (fun w : K => w / (1 - w)^2) ((1 + z) / (1 - z)^3) z := by
  have d := hasDerivAt_id' z
  convert d.div ((d.const_sub 1).pow 2) (pow_ne_zero 2 hz) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

private lemma upperGrowth {f : ℂ → ℂ} (hf : NormalizedUnivalent f)
    {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ‖f (r * u)‖ ≤ r / (1 - r)^2 := by
  let F := fun t : ℝ => f (t * u)
  let V := fun t : ℝ => deriv f (t * u) * u
  let B := fun t : ℝ => t / (1 - t)^2
  let W := fun t : ℝ => (1 + t) / (1 - t)^3
  have radialNorm (t : ℝ) (ht : 0 ≤ t) : ‖(t : ℂ) * u‖ = t := by
    simp [hu, abs_of_nonneg ht]
  have disk (t : ℝ) (ht : t ∈ Icc 0 r) : (t : ℂ) * u ∈ unitDisk :=
    (radialNorm t ht.1).trans_lt (ht.2.trans_lt hr1)
  have dF (t : ℝ) (ht : t ∈ Icc 0 r) : HasDerivAt F (V t) t := by
    simpa [F, V, Function.comp_def] using
      ((hf.1.2 _ (disk t ht)).hasDerivAt.comp (t : ℂ)
        ((hasDerivAt_id' (t : ℂ)).mul_const u)).comp_ofReal
  have dB (t : ℝ) (ht : t ∈ Icc 0 r) : HasDerivAt B (W t) t :=
    koebeDeriv (sub_pos.mpr (ht.2.trans_lt hr1)).ne'
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := F) (f' := V) (B := B) (B' := W) (a := 0) (b := r)
    (fun t ht => (dF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dF t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [F, B, hf.2.2.1])
    (fun t ht => (dB t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dB t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    ?_ (right_mem_Icc.mpr hr)
  intro t ht
  have h := (Distortion.distortion f hf _ (disk t (Ico_subset_Icc_self ht))).2
  rw [radialNorm t ht.1] at h
  unfold V
  rw [norm_mul, hu, mul_one]
  exact h

theorem growthDistortion : Specs.FourVolumeAnalysis.AN04.D05_03.growthDistortion_type := by
  intro f hf z r h hr
  subst r
  obtain ⟨hl, hu⟩ := Distortion.distortion f hf z hr
  refine ⟨hl, hu, LowerGrowth.lowerGrowth f hf z hr, ?_⟩
  by_cases hz : z = 0
  · simp [hz, hf.2.2.1]
  have hn := norm_ne_zero_iff.mpr hz
  have hunit : ‖z / (‖z‖ : ℂ)‖ = 1 := by simp [hn]
  simpa only [mul_div_cancel₀ z (by exact_mod_cast hn : (‖z‖ : ℂ) ≠ 0)] using
    upperGrowth hf hunit (norm_nonneg z) hr

theorem sharpness : Specs.FourVolumeAnalysis.AN04.D05_03.sharpness_type := by
  refine ⟨?_, ?_⟩
  · simpa only [one_mul] using (KoebeCoefficient.koebeRotation 1 norm_one).1
  intro r hr hr1
  have hm := sub_pos.mpr hr1
  have hp : 0 < 1 + r := by positivity
  have pm : 1 - (r : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have pp : 1 - -(r : ℂ) ≠ 0 := by rw [sub_neg_eq_add]; exact_mod_cast hp.ne'
  have nm : ‖1 - (r : ℂ)‖ = 1 - r := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hm]
  have np : ‖1 + (r : ℂ)‖ = 1 + r := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp]
  simp only [(koebeDeriv pm).deriv, (koebeDeriv pp).deriv, norm_div, norm_pow,
    sub_neg_eq_add, ← sub_eq_add_neg, nm, np, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr, and_self]

end FourVolumeAnalysis.AN04.D05_03
