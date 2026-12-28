import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C01_05

open Filter Topology

namespace FourVolumeAnalysis.AN02

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}

theorem segment_linear_error_le
    {x y : E} (_hU : IsOpen U) (_hseg : segment ℝ x y ⊆ U)
    (hf : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    (A : E →L[ℝ] F) {M : ℝ} (_hM : 0 ≤ M)
    (hb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z - A‖ ≤ M) :
    ‖f y - f x - A (y - x)‖ ≤ M * ‖y - x‖ := by
  exact (convex_segment x y : Convex ℝ (segment ℝ x y)).norm_image_sub_le_of_norm_fderiv_le' hf hb
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

theorem segment_norm_sub_le
    {x y : E} (_hU : IsOpen U) (_hseg : segment ℝ x y ⊆ U)
    (hf : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    {M : ℝ} (_hM : 0 ≤ M) (hb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z‖ ≤ M) :
    ‖f y - f x‖ ≤ M * ‖y - x‖ := by
  exact (convex_segment x y : Convex ℝ (segment ℝ x y)).norm_image_sub_le_of_norm_fderiv_le hf hb
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

theorem lipschitzOnWith_of_fderiv_bound
    (_hU : IsOpen U) (hc : Convex ℝ U) (hf : ∀ z ∈ U, DifferentiableAt ℝ f z)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z ∈ U, ‖fderiv ℝ f z‖ ≤ M) :
    LipschitzOnWith ⟨M, hM⟩ f U := by
  exact hc.lipschitzOnWith_of_nnnorm_fderiv_le hf (fun z hz => hb z hz)

theorem exists_ball_linear_error_le
    {a : E} (hU : IsOpen U) (ha : a ∈ U) (hf : ∀ᶠ z in 𝓝 a, DifferentiableAt ℝ f z)
    (hc : ContinuousAt (fderiv ℝ f) a) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball a r ⊆ U ∧
      ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r,
        ‖f y - f x - fderiv ℝ f a (y - x)‖ ≤ ε * ‖y - x‖ := by
  have hnear : ∀ᶠ z in 𝓝 a, z ∈ U ∧ DifferentiableAt ℝ f z ∧
      ‖fderiv ℝ f z - fderiv ℝ f a‖ ≤ ε := by
    filter_upwards [hU.mem_nhds ha, hf, hc.preimage_mem_nhds (Metric.ball_mem_nhds _ he)]
      with z hz hd hb
    exact ⟨hz, hd, le_of_lt (by simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hb)⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r, hr, fun z hz => (hball hz).1, ?_⟩
  intro x hx y hy
  exact (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hball hz).2.1) (fun z hz => (hball hz).2.2) hx hy

end FourVolumeAnalysis.AN02
