import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C04_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Gaussian
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace FourVolumes.EQ01.C04_06
open P201 (Space spatialMeasure)
open P201.Heat

theorem kernel : Spec.kernel := kernelProperties
theorem semigroup : Spec.semigroup := lpSemigroup

private lemma component_bound {𝕜 : Type} [RCLike 𝕜] (z : 𝕜) :
    ‖z‖ ≤ ‖RCLike.re z‖ + ‖RCLike.im z‖ := by
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split <;> simp
  conv_lhs => rw [← RCLike.re_add_im z]
  apply (norm_add_le _ _).trans
  rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hI)

theorem recovery : Spec.recovery := by
  intro n hn 𝕜 _ g hg hb
  obtain ⟨M,hM⟩ := hb
  have hi : ∀ t > 0, ∀ x, Integrable
      (fun y => gaussianKernel n t (x - y) • g y) (spatialMeasure n) :=
    fun t ht x => ((gaussianIntegrable n hn t ht).comp_sub_left x).smul_bdd M
      hg.continuous.aestronglyMeasurable (.of_forall hM)
  refine ⟨hi, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  have aux (L : 𝕜 →L[ℝ] ℝ) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, ‖L (g x - heatConvolution t g x)‖ < ε / 2 := by
    have h := (boundedUniformRecovery n hn (fun x => L (g x))
      (L.uniformContinuous.comp hg) ⟨‖L‖ * M, fun x =>
        (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _))⟩).2
    filter_upwards [Metric.tendstoUniformly_iff.mp h _ (half_pos hε),
      self_mem_nhdsWithin] with t ht (ht' : 0 < t)
    intro x
    rw [map_sub, show L (heatConvolution t g x) = heatConvolution t (fun y => L (g y)) x by
      change L (∫ y, gaussianKernel n t (x-y) • g y ∂spatialMeasure n) = _
      rw [← L.integral_comp_comm (hi t ht' x)]
      simp only [map_smul]
      rfl]
    simpa only [dist_eq_norm] using ht x
  filter_upwards [aux RCLike.reCLM, aux RCLike.imCLM] with t hr hi'
  intro x
  rw [dist_eq_norm]
  exact (component_bound _).trans_lt ((add_lt_add (hr x) (hi' x)).trans_eq (add_halves ε))

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

private def step (i : Fin n) (x : Space n) : 𝕜 := if 0 < x i then 1 else 0

private lemma step_meas (i : Fin n) : Measurable (step (𝕜 := 𝕜) i) :=
  Measurable.ite (measurableSet_lt measurable_const
    (PiLp.continuous_apply 2 _ i).measurable) measurable_const measurable_const

private lemma step_bound (i : Fin n) (x : Space n) : ‖step (𝕜 := 𝕜) i x‖ ≤ 1 := by
  unfold step
  split <;> simp

private lemma off_plane (i : Fin n) : ∀ᵐ x : Space n, x i ≠ 0 := by
  let L : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
  rw [ae_iff]
  simp only [not_ne_iff]
  apply Measure.addHaar_submodule volume (LinearMap.ker L.toLinearMap)
  intro h
  have hm : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker L.toLinearMap := h.symm ▸ Submodule.mem_top
  change EuclideanSpace.single i (1 : ℝ) i = 0 at hm
  simp at hm

private lemma smooth_step (hn : 1 ≤ n) (i : Fin n) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (heatConvolution t (step (𝕜 := 𝕜) i)) 0 := by
  let F (x y : Space n) := gaussianKernel n t y • (step i (x - y) : 𝕜)
  have hi : Integrable (gaussianKernel n t) := gaussianIntegrable n hn t ht
  simp_rw [show heatConvolution t (step (𝕜 := 𝕜) i) =
      fun x => ∫ y, F x y from funext (heatConvolution_swap _ _)]
  apply tendsto_integral_filter_of_dominated_convergence (F := F) (f := F 0)
    (gaussianKernel n t) _ _ hi
  · filter_upwards [off_plane i] with y hy
    have hc : Tendsto (fun x : Space n => (x-y) i) (𝓝 0) (𝓝 (-y i)) := by
      simpa [Function.comp_def] using! ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp
        (continuous_id.sub (continuous_const (y := y)))).tendsto (0 : Space n)
    apply tendsto_const_nhds.congr'
    rcases hy.lt_or_gt with h | h
    · filter_upwards [hc.eventually (Ioi_mem_nhds (neg_pos.mpr h))] with x hx
      simp only [F, step, ite_eq_left (show 0 < (x-y) i from hx)]
      simp [h]
    · filter_upwards [hc.eventually (Iio_mem_nhds (neg_neg_of_pos h))] with x hx
      have hx' : ¬ 0 < (x-y) i := not_lt.mpr (le_of_lt hx)
      simp only [F, step, ite_eq_right hx']
      simp [h.not_gt]
  · exact .of_forall fun x => hi.aestronglyMeasurable.smul
      ((step_meas i).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · refine .of_forall fun x => .of_forall fun y => ?_
    unfold F
    rw [norm_smul, Real.norm_of_nonneg (gaussianNonnegative n hn t ht y)]
    exact mul_le_of_le_one_right (gaussianNonnegative n hn t ht y) (step_bound _ _)

private lemma jump (i : Fin n) (u : Space n → 𝕜) (hu : ContinuousAt u 0)
    (h : ∀ᵐ x, dist (u x) (step i x) < 1/4) : False := by
  have hn := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hu (1/4) (by norm_num)
  obtain ⟨x,hx,hp,ha,hb⟩ := mem_closure_iff_nhds.mp
    (Measure.dense_of_ae ((off_plane i).and (h.and hn)) 0) _ (Metric.ball_mem_nhds _ hδ)
  have h1 := hd (x := x) hx
  have h2 := hd (x := -x) (by simpa [dist_zero_right] using
    (show dist x 0 < δ from hx))
  change dist (u (-x)) (step i (-x)) < 1/4 at hb
  have he : dist (step i x : 𝕜) (step i (-x)) = 1 := by
    change x i ≠ 0 at hp
    rcases hp.lt_or_gt with hlt | hgt
    · simp [step, hlt, hlt.not_gt]
    · simp [step, hgt, hgt.not_gt]
  have ha' := dist_triangle (step i x) (u x) (u 0)
  have hb' := dist_triangle (step i (-x)) (u (-x)) (u 0)
  have hc := dist_triangle_right (step i x : 𝕜) (step i (-x)) (u 0)
  rw [dist_comm (step i x) (u x)] at ha'
  rw [dist_comm (step i (-x)) (u (-x))] at hb'
  linarith

theorem endpoint : Spec.endpoint := by
  intro n hn 𝕜 _ S hS
  let i : Fin n := ⟨0, hn⟩
  have hm : MemLp (step (𝕜 := 𝕜) i) ∞ (spatialMeasure n) :=
    memLp_top_of_bound (step_meas i).aestronglyMeasurable 1 (.of_forall (step_bound i))
  let f := hm.toLp _
  have hf : ⇑f =ᵐ[spatialMeasure n] step i := hm.coeFn_toLp
  refine ⟨f, hf, ?_⟩
  intro hc
  have hz : S 0 f = f := by
    apply Lp.ext
    simpa [heatFlow, P201Specs.Heat.heatFlow] using hS 0 f
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), dist (S t f) (S 0 f) < 1/4 :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/4))
  obtain ⟨t, ht, ht0⟩ := (hsmall.and self_mem_nhdsWithin).exists
  change 0 < t at ht0
  rw [hz, dist_eq_norm] at ht
  apply jump i _ (smooth_step (𝕜 := 𝕜) hn i (NNReal.coe_pos.mpr ht0))
  have hb : ∀ᵐ x ∂spatialMeasure n, ‖(S t f - f) x‖ ≤ ‖S t f - f‖ :=
    ae_le_lpNorm_exponent_top (Lp.memLp _)
  filter_upwards [hb, Lp.coeFn_sub (S t f) f, hS t f, hf] with x hx hs he hg
  have heq : S t f x = heatConvolution t (step i) x := by
    rw [he]
    change (if t = 0 then ⇑f else heatConvolution t f) x = _
    rw [ite_eq_right ht0.ne']
    exact integral_congr_ae (hf.mono fun y hy => by simp only [hy])
  rw [hs, Pi.sub_apply, heq, hg] at hx
  rw [dist_eq_norm]
  exact hx.trans_lt ht

end FourVolumes.EQ01.C04_06
