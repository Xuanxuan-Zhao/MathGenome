import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RapidMollification
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory JointExpansions.AN19 Filter Metric
open scoped ContDiff Topology Convolution RealInnerProductSpace
namespace JointExpansions.AN16.RapidMollification

theorem kernels : Expected.kernels := by
  intro n ε h
  let b : ContDiffBump (0 : E n) := ⟨ε/4, ε/2, by linarith, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed,
    ?_, b.nonneg_normed, b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  exact closedBall_subset_ball (half_lt_self h)

theorem convergence : Expected.convergence := by
  intro n f hf φ hφ
  rw [Metric.tendstoLocallyUniformly_iff]
  intro r hr x
  obtain ⟨δ, hd, hh⟩ := Metric.continuousAt_iff.mp (hf.1.continuousAt (x := x))
    (r/4) (by linarith)
  refine ⟨ball x (δ/2), ball_mem_nhds _ (half_pos hd), ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos hd))] with ε he hε
  obtain ⟨_, _, hs, hn, hi⟩ := hφ ε he
  intro y hy
  rw [dist_comm]
  refine lt_of_le_of_lt (dist_convolution_le (half_pos hr).le
    (subset_tsupport _ |>.trans hs) hn hi hf.1.aestronglyMeasurable ?_) (half_lt_self hr)
  intro z hz
  have h1 : dist y x < δ/2 := hy
  have h2 : dist z y < ε := hz
  change ε < δ/2 at hε
  exact (dist_triangle _ (f x) _).trans (by
    rw [dist_comm (f x)]
    linarith [hh (x := y) (by linarith), hh (x := z) (by linarith [dist_triangle z y x])])

variable {n : ℕ} {f : E n → ℂ}

private lemma weight {k : ℕ} {C : ℝ}
    (h : ∀ x, (1 + ‖x‖)^k * ‖f x‖ ≤ C) (x y : E n) :
    (1 + ‖x‖)^k * ‖f (x-y)‖ ≤ (1 + ‖y‖)^k * C := by
  have h1 : 1 + ‖x‖ ≤ (1 + ‖y‖) * (1 + ‖x-y‖) := by
    have ht := norm_add_le (x-y) y
    rw [sub_add_cancel] at ht
    nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg (x-y))]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 k)
    (norm_nonneg _)).trans
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

private lemma decay (hf : Rapid f) (k j : ℕ)
    {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (L : A →L[ℝ] ℂ →L[ℝ] B) {g : E n → A}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ D : ℝ, ∀ x, ‖x‖^k * ‖iteratedFDeriv ℝ j (g ⋆[L, volume] f) x‖ ≤ D := by
  induction j generalizing A B with
  | zero =>
    obtain ⟨C,h⟩ := hf.2 k
    let w := fun y => ‖L‖ * ‖g y‖ * ((1 + ‖y‖)^k * C)
    have hw : Integrable w := by
      apply Continuous.integrable_of_hasCompactSupport
      · unfold w
        exact (continuous_const.mul hg.continuous.norm).mul (by fun_prop)
      · exact (hc.norm.mul_left (f := fun _ => ‖L‖)).mul_right (f' := fun y => (1 + ‖y‖)^k * C)
    refine ⟨∫ y, w y, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero, convolution_def]
    apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans
    rw [← integral_const_mul]
    apply integral_mono _ hw
    · intro y
      apply (mul_le_mul_of_nonneg_left (L.le_opNorm₂ _ _) (by positivity)).trans
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg x) (by linarith : ‖x‖ ≤ 1 + ‖x‖) k)
        (norm_nonneg _)).trans (weight h x y)
    · exact (Integrable.norm (hc.convolutionExists_left L hg.continuous
        (hf.1.locallyIntegrable (μ := volume)) x)).const_mul _
  | succ j ih =>
    have he : fderiv ℝ (g ⋆[L, volume] f) =
        (fderiv ℝ g ⋆[L.precompL (E n), volume] f) := by
      funext x
      exact (hc.hasFDerivAt_convolution_left L (hg.of_le (by simp))
        hf.1.locallyIntegrable x).fderiv
    simp_rw [← norm_iteratedFDeriv_fderiv, he]
    exact ih _ (hg.fderiv_right (by simp)) (hc.fderiv ℝ)

theorem schwartz : Expected.schwartz := by
  intro n f hf ε φ h
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)
  exact ⟨⟨mollify φ f, h.2.1.contDiff_convolution_left L h.1
    (hf.1.locallyIntegrable (μ := volume)), fun k j => decay hf k j L h.1 h.2.1⟩, rfl⟩

private lemma planeBound (hf : Rapid f) (v : Direction n) :
    ∃ (k : ℕ) (C : ℝ) (w : perp v → ℝ), Integrable w ∧
      ∀ (z : perp v) (y : E n), ‖f (z.val - y)‖ ≤ w z * ((1 + ‖y‖)^k * C) := by
  let k := Module.finrank ℝ (perp v) + 1
  obtain ⟨C,h⟩ := hf.2 k
  refine ⟨k,C,fun z => (1 + ‖z‖)^(-(k : ℝ)), integrable_one_add_norm
    (by simp [k]), fun z y => ?_⟩
  dsimp only
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, le_inv_mul_iff₀ (by positivity)]
  exact weight h z.val y

theorem planes : Expected.planes := by
  intro n f hf v s
  obtain ⟨k,C,w,hw,h⟩ := planeBound hf v
  unfold subspaceVolume
  apply (hw.mul_const ((1 + ‖-(s • v.val)‖)^k * C)).mono'
  · exact (hf.1.comp (continuous_const.add continuous_subtype_val)).aestronglyMeasurable
  · filter_upwards with z
    simpa only [sub_neg_eq_add, add_comm z.val] using h z (-(s • v.val))

private lemma translate (f : E n → ℂ) (v : Direction n) (s : ℝ) (y : E n) :
    (∫ z : perp v, f (s • v.val + z.val - y)) = R f v (s - dot y v.val) := by
  have hv : ‖v.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using v.property
  let u : perp v := ⟨dot y v.val • v.val - y, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    simp [dot]⟩
  unfold R subspaceVolume
  rw [← integral_add_left_eq_self (fun z : perp v =>
    f ((s - dot y v.val) • v.val + z.val)) u]
  apply integral_congr_ae
  filter_upwards with z
  dsimp [u]
  rw [sub_smul]
  congr 1
  abel

theorem commute : Expected.commute := by
  intro n f hf ε φ hφ v s
  obtain ⟨k,C,w,hw,h⟩ := planeBound hf v
  let a := s • v.val
  let b := fun y => ‖φ y‖ * ((1 + ‖y - a‖)^k * C)
  have hb : Integrable b := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hφ.1.continuous.norm.mul (by fun_prop)
    · exact hφ.2.1.norm.mul_right (f' := fun y => (1 + ‖y - a‖)^k * C)
  let F := fun (z : perp v) (y : E n) => φ y • f (a + z.val - y)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (hw.mul_prod hb).mono'
    · apply Continuous.aestronglyMeasurable
      exact (hφ.1.continuous.comp continuous_snd).smul (hf.1.comp
        ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).sub continuous_snd))
    filter_upwards with p
    rcases p with ⟨z,y⟩
    change ‖φ y • f (a + z.val - y)‖ ≤ w z * (‖φ y‖ * _)
    rw [norm_smul, mul_left_comm, show a + z.val - y = z.val - (y - a) by abel]
    exact mul_le_mul_of_nonneg_left (h z _) (norm_nonneg _)
  have he : (fun y => ∫ z, F z y) = fun y => φ y • R f v (s - dot y v.val) := by
    funext y
    unfold F a
    rw [integral_smul, translate]
  constructor
  · rw [← he]
    exact hi.integral_prod_right
  · rw [← he]
    change (∫ z : perp v, ∫ y, F z y) = _
    exact integral_integral_swap (f := F) hi

end JointExpansions.AN16.RapidMollification
