import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.LebesgueCircle
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CircleMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open MeasureTheory Filter ExpandedFA.PartIV.PositiveHarmonic Set
open scoped Topology Real ENNReal
namespace FourVolumeAnalysis.AN04.LebesgueCircle

def LebesguePoint : LebesgueCircleSpec.LebesguePointType := LebesgueCircleSpec.LebesguePoint

theorem locallyIntegrable_exp {g : Circle → ℂ} (hg : Integrable g circleHaar) :
    LocallyIntegrable (fun t => g (Circle.exp t)) volume := by
  have h : Integrable (g ∘ CircleMeasure.circleEquiv) (volume : Measure (AddCircle (2 * π))) :=
    (CircleMeasure.preserving.integrable_comp_of_integrable hg).smul_measure
      (c := ENNReal.ofReal (2 * π)) ENNReal.ofReal_ne_top
  intro x
  refine ⟨Ioc (x - π) (x - π + 2 * π), Ioc_mem_nhds (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]), ?_⟩
  simpa only [IntegrableOn, Function.comp_def, CircleMeasure.circleEquiv_real] using
    (AddCircle.measurePreserving_mk (2 * π) (x - π)).integrable_comp_of_integrable h

theorem ae_lebesguePoint {g : Circle → ℂ} (hg : Integrable g circleHaar) :
    ∀ᵐ ζ ∂circleHaar, LebesguePoint g ζ := by
  have h : ∀ᵐ x : ℝ, LebesguePoint g (Circle.exp x) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
      (locallyIntegrable_exp hg) 0] with x hx
    exact ⟨x, rfl, hx (fun _ : ℝ => x) id tendsto_id (by simp)⟩
  rw [← CircleMeasure.preserving.map_eq, CircleMeasure.circleEquiv.measurableEmbedding.ae_map_iff]
  apply (Measure.ae_ennreal_smul_measure_iff
    (c := ENNReal.ofReal (2 * π)) (by positivity)).mp
  change ∀ᵐ t : AddCircle (2 * π), LebesguePoint g (CircleMeasure.circleEquiv t)
  have mp := (measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc (2 * π) (a := 0))
  filter_upwards [mp.quasiMeasurePreserving.ae (ae_restrict_of_ae h)] with t ht
  simpa only [Function.comp_apply, ← CircleMeasure.circleEquiv_real, AddCircle.coe_equivIoc] using ht

private theorem angle_bound {x t s : ℝ} (ht : t ∈ Ioc (x - π) (x - π + 2 * π))
    (hs : ‖(Circle.exp t : ℂ) - Circle.exp x‖ ≤ s) :
    t ∈ Metric.closedBall x (π / 2 * s) := by
  have e : ‖(Circle.exp t : ℂ) - Circle.exp x‖ = 2 * |Real.sin ((t - x) / 2)| := by
    calc
      _ = ‖((Circle.exp (t - x) : ℂ) - 1) * Circle.exp x‖ := by
        rw [sub_mul, one_mul, ← Circle.coe_mul, ← Circle.exp_add, sub_add_cancel]
      _ = _ := by
        rw [norm_mul, Circle.norm_coe, mul_one, Circle.coe_exp, mul_comm,
          Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [e] at hs
  have h := Real.mul_abs_le_abs_sin (x := (t - x) / 2)
    (abs_le.mpr (by constructor <;> linarith [ht.1, ht.2]))
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  field_simp at h
  rw [Metric.mem_closedBall, Real.dist_eq]
  nlinarith [Real.pi_pos]

private theorem chord_bound {g : Circle → ℂ} (hg : Integrable g circleHaar) (x s : ℝ) :
    (∫ η in {η : Circle | ‖(η : ℂ) - Circle.exp x‖ ≤ s},
      ‖g η - g (Circle.exp x)‖ ∂circleHaar) ≤
    (2 * π)⁻¹ * ∫ t in Metric.closedBall x (π / 2 * s), ‖g (Circle.exp t) - g (Circle.exp x)‖ := by
  let S := {η : Circle | ‖(η : ℂ) - Circle.exp x‖ ≤ s}
  let f := fun η => ‖g η - g (Circle.exp x)‖
  have hm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have he : (fun t => S.indicator f (Circle.exp t)) =
      (Circle.exp ⁻¹' S).indicator (fun t => f (Circle.exp t)) := by
    ext t
    simp [Set.indicator, Set.mem_preimage]
  change (∫ η in S, f η ∂circleHaar) ≤ _
  rw [← integral_indicator hm, ← CircleMeasure.integral_comp, Hardy.dm, HardySpec.dm,
    AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage (2 * π) (x - π), smul_eq_mul]
  simp only [CircleMeasure.circleEquiv_real]
  rw [he, setIntegral_indicator (hm.preimage Circle.exp.continuous.measurable)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi := (locallyIntegrable_exp hg).integrableOn_isCompact
    (isCompact_closedBall x (π / 2 * s))
  apply setIntegral_mono_set (hi.sub (integrableOn_const ((isCompact_closedBall _ _).measure_lt_top.ne))).norm
    (Eventually.of_forall fun _ => norm_nonneg _)
  exact Eventually.of_forall fun t ht => angle_bound ht.1 ht.2

theorem chord_isLittleO {g : Circle → ℂ} (hg : Integrable g circleHaar)
    {ζ : Circle} (hζ : LebesguePoint g ζ) :
    Asymptotics.IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => ∫ η in {η : Circle | ‖(η : ℂ) - ζ‖ ≤ s}, ‖g η - g ζ‖ ∂circleHaar)
      (fun s => s) := by
  obtain ⟨x, rfl, hx⟩ := hζ
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have ht : Tendsto (fun s : ℝ => π / 2 * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hp.mono fun s hs => show 0 < π / 2 * s by positivity⟩
    simpa using (tendsto_const_nhds (x := π / 2)).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
  apply Asymptotics.isLittleO_of_tendsto' (hp.mono fun s hs h => (hs.ne' h).elim)
  have hu := (hx.comp ht).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hp] with s hs
    exact div_nonneg (integral_nonneg fun _ => norm_nonneg _) hs.le
  · filter_upwards [hp] with s hs
    refine (div_le_div_of_nonneg_right (chord_bound hg x s) hs.le).trans ?_
    simp only [Function.comp_apply, setAverage_eq, Real.volume_real_closedBall
      (show 0 ≤ π / 2 * s by positivity), smul_eq_mul]
    apply le_of_eq
    field_simp

end FourVolumeAnalysis.AN04.LebesgueCircle
