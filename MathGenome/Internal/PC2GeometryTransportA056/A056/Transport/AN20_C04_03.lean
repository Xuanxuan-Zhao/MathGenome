import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C04_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPowerOptimum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace A056.OT

private lemma weightedDiracIntegrable (f : ℝ → ℝ) (a x : ℝ) :
    Integrable f (ENNReal.ofReal a • Measure.dirac x) :=
  (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem escapingMoment : Spec.escapingMoment := by
  intro p hp
  have pos : 0 < p := zero_lt_one.trans_le hp
  let j : ℕ → ℝ := fun n => n + 1
  let w := fun n => j n ^ (-p)
  have hj (n) : 1 ≤ j n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have jp (n) := zero_lt_one.trans_le (hj n)
  have hw (n) : 0 ≤ w n := Real.rpow_nonneg (jp n).le _
  have hc (n) : 0 ≤ 1 - w n := sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos (hj n) (neg_nonpos.mpr pos.le))
  let m (n : ℕ) : Measure ℝ := ENNReal.ofReal (1 - w n) • Measure.dirac 0 +
    ENNReal.ofReal (w n) • Measure.dirac (j n)
  have prob (n) : IsProbabilityMeasure (m n) := by
    constructor
    simp [m, ← ENNReal.ofReal_add (hc n) (hw n)]
  let μ : ℕ → Pp ℝ p hp := fun n => ⟨⟨m n, prob n⟩, 0,
    (weightedDiracIntegrable _ _ _).add_measure (weightedDiracIntegrable _ _ _)⟩
  let δ : Pp ℝ p hp := ⟨⟨Measure.dirac 0, inferInstance⟩, 0, integrable_dirac enorm_lt_top⟩
  have eval (n) (f : ℝ → ℝ) :
      (∫ x, f x ∂((μ n).law : Measure ℝ)) = (1 - w n) * f 0 + w n * f (j n) := by
    change (∫ x, f x ∂m n) = _
    unfold m
    rw [integral_add_measure (weightedDiracIntegrable _ _ _) (weightedDiracIntegrable _ _ _)]
    simp [integral_smul_measure, ENNReal.toReal_ofReal (hc n), ENNReal.toReal_ofReal (hw n)]
  have unit (n) : Wp (μ n) δ = 1 := by
    obtain ⟨d, hd, he⟩ := wp_dirac (μ n) 0
    have eq : d = δ := Subtype.ext (ProbabilityMeasure.toMeasure_injective hd)
    rw [eq, eval, dist_self, Real.zero_rpow pos.ne', mul_zero, zero_add,
      dist_zero_left, Real.norm_eq_abs, abs_of_pos (jp n)] at he
    unfold w at he
    rw [Real.rpow_neg (jp n).le, inv_mul_cancel₀ (Real.rpow_pos_of_pos (jp n) p).ne'] at he
    rw [← Real.rpow_rpow_inv (wp_nonneg (μ n) δ) pos.ne', he, Real.one_rpow]
  refine ⟨μ, δ, rfl, fun _ => rfl, ?_, unit, ?_⟩
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have tj : Tendsto j atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have tw : Tendsto w atTop (𝓝 0) := (tendsto_rpow_neg_atTop pos).comp tj
    have small := tw.zero_mul_isBoundedUnder_le (g := fun n => f (j n))
      ⟨‖f‖, eventually_map.mpr (Eventually.of_forall fun n => f.norm_coe_le_norm (j n))⟩
    change Tendsto _ _ (𝓝 (∫ x, f x ∂Measure.dirac (0 : ℝ)))
    simp_rw [eval, integral_dirac]
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub tw).mul_const (f 0) |>.add small)
  · intro h
    simp_rw [unit] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

end A056.OT
