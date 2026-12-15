import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MNormDual
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPeriodic
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MFieldEnergy
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Geo05

private theorem euclideanNorm_ofLp (v : EuclideanSpace ℝ (Fin 2)) :
    euclideanNorm.1 (WithLp.ofLp v) = ‖v‖ := rfl

private theorem lipschitz_dualNorm_ofLp (F : PlaneNorm) :
    ∃ C : ℝ≥0, LipschitzWith C
      (fun v : EuclideanSpace ℝ (Fin 2) => dualNorm F (WithLp.ofLp v)) := by
  obtain ⟨D, hD⟩ := dualNorm_isNorm F
  obtain ⟨_, C, _, hC, hcompare⟩ := dualNorm_comparison_euclidean F
  refine ⟨⟨C, hC.le⟩, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  simp only [dist_eq_norm, ← hD]
  calc
    ‖D.1 (WithLp.ofLp v) - D.1 (WithLp.ofLp w)‖
        ≤ D.1 (WithLp.ofLp (v - w)) :=
      D.1.norm_sub_map_le_sub (WithLp.ofLp v) (WithLp.ofLp w)
    _ ≤ C * ‖v - w‖ := by
      rw [hD, ← euclideanNorm_ofLp (v - w)]
      exact (hcompare _).2

private theorem dualNorm_ofLp_zero (F : PlaneNorm) :
    dualNorm F (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 2))) = 0 := by
  obtain ⟨D, hD⟩ := dualNorm_isNorm F
  rw [WithLp.ofLp_zero, ← hD, map_zero]

theorem integrable_sq_dualNorm (F : PlaneNorm) (G : TorusVectorL2) :
    Integrable (fun x => (dualNorm F (WithLp.ofLp (G x))) ^ 2) haar := by
  obtain ⟨_, hL⟩ := lipschitz_dualNorm_ofLp F
  exact (hL.comp_memLp (dualNorm_ofLp_zero F) (Lp.memLp G)).integrable_sq

private theorem integral_sq_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : Lp V 2 haar) : (∫ x, ‖G x‖ ^ 2 ∂haar) = ‖G‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq G, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem fieldEnergy_bounds (F : PlaneNorm) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ G : TorusVectorL2, c * ‖G‖ ^ 2 ≤ fieldEnergy F G ∧
        fieldEnergy F G ≤ C * ‖G‖ ^ 2 := by
  obtain ⟨c, C, hc, hC, hcompare⟩ := dualNorm_comparison_euclidean F
  refine ⟨(1 / 2) * c ^ 2, (1 / 2) * C ^ 2, by positivity, by positivity, fun G => ?_⟩
  have hnorm := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp (Lp.memLp G)
  have hlower := integral_mono (hnorm.const_mul (c ^ 2)) (integrable_sq_dualNorm F G) (fun x => by
    have h := (hcompare (WithLp.ofLp (G x))).1
    rw [euclideanNorm_ofLp] at h
    dsimp
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) h 2)
  have hupper := integral_mono (integrable_sq_dualNorm F G) (hnorm.const_mul (C ^ 2)) (fun x => by
    have h := (hcompare (WithLp.ofLp (G x))).2
    have hnonneg := (hcompare (WithLp.ofLp (G x))).1
    rw [euclideanNorm_ofLp] at h hnonneg
    dsimp
    rw [← mul_pow]
    exact pow_le_pow_left₀ ((mul_nonneg hc.le (norm_nonneg _)).trans hnonneg) h 2)
  rw [integral_const_mul, integral_sq_norm] at hlower hupper
  unfold fieldEnergy MPeriodicSpec.fieldEnergy
  constructor
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlower (by norm_num)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hupper (by norm_num)

theorem fieldEnergy_continuous (F : PlaneNorm) : Continuous (fieldEnergy F) := by
  obtain ⟨_, hL⟩ := lipschitz_dualNorm_ofLp F
  let d : TorusVectorL2 → TorusL2 := hL.compLp (dualNorm_ofLp_zero F)
  have hd : Continuous d := hL.continuous_compLp _
  have henergy : fieldEnergy F = fun G => (1 / 2 : ℝ) * ‖d G‖ ^ 2 := by
    funext G
    unfold fieldEnergy MPeriodicSpec.fieldEnergy
    rw [← integral_sq_norm (d G)]
    congr 1
    apply integral_congr_ae
    filter_upwards [hL.coeFn_compLp (dualNorm_ofLp_zero F) G] with x hx
    rw [show d G x = dualNorm F (WithLp.ofLp (G x)) from hx]
    simp
  rw [henergy]
  exact continuous_const.mul (hd.norm.pow 2)

private theorem sq_seminorm_convex (D : PlaneNorm) (v w : E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (D.1 (a • v + b • w)) ^ 2 ≤ a * (D.1 v) ^ 2 + b * (D.1 w) ^ 2 := by
  have htri := map_add_le_add D.1 (a • v) (b • w)
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at htri
  calc
    (D.1 (a • v + b • w)) ^ 2 ≤ (a * D.1 v + b * D.1 w) ^ 2 :=
      pow_le_pow_left₀ (apply_nonneg _ _) htri 2
    _ ≤ a * (D.1 v) ^ 2 + b * (D.1 w) ^ 2 := by
      have hid : a * (D.1 v) ^ 2 + b * (D.1 w) ^ 2 - (a * D.1 v + b * D.1 w) ^ 2 =
          a * b * (D.1 v - D.1 w) ^ 2 := by
        linear_combination -(a * (D.1 v)^2 + b * (D.1 w)^2) * hab
      exact sub_nonneg.mp (hid.symm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))

theorem fieldEnergy_convex (F : PlaneNorm) : ConvexOn ℝ Set.univ (fieldEnergy F) := by
  refine ⟨convex_univ, ?_⟩
  intro G _ H _ a b ha hb hab
  obtain ⟨D, hD⟩ := dualNorm_isNorm F
  have hG := (integrable_sq_dualNorm F G).const_mul a
  have hH := (integrable_sq_dualNorm F H).const_mul b
  have h := integral_mono_ae (integrable_sq_dualNorm F (a • G + b • H)) (hG.add hH) (by
    filter_upwards [Lp.coeFn_add (a • G) (b • H), Lp.coeFn_smul a G, Lp.coeFn_smul b H]
      with x hx hxG hxH
    simp only [Pi.add_apply, Pi.smul_apply] at hx hxG hxH
    simpa only [Pi.add_apply, hx, hxG, hxH, WithLp.ofLp_add, WithLp.ofLp_smul, ← hD]
      using sq_seminorm_convex D (WithLp.ofLp (G x)) (WithLp.ofLp (H x)) ha hb hab)
  rw [integral_add' hG hH, integral_const_mul, integral_const_mul] at h
  unfold fieldEnergy MPeriodicSpec.fieldEnergy
  simp only [smul_eq_mul]
  convert mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 1 / 2 by norm_num) using 1
  ring

theorem fieldEnergy_weakLowerSemicontinuous (F : PlaneNorm) :
    LowerSemicontinuous (fun G : WeakSpace ℝ TorusVectorL2 =>
      fieldEnergy F ((toWeakSpace ℝ TorusVectorL2).symm G)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  let s : Set TorusVectorL2 := {G | fieldEnergy F G ≤ r}
  have hclosed : IsClosed s := isClosed_le (fieldEnergy_continuous F) continuous_const
  have hconvex : Convex ℝ s := by
    simpa [s] using (fieldEnergy_convex F).convex_le r
  have himage := hconvex.toWeakSpace_closure ℝ
  rw [hclosed.closure_eq] at himage
  have heq : (fun G => fieldEnergy F ((toWeakSpace ℝ TorusVectorL2).symm G)) ⁻¹'
      Set.Iic r = toWeakSpace ℝ TorusVectorL2 '' s := by
    ext G
    constructor
    · intro h
      exact ⟨_, h, (toWeakSpace ℝ TorusVectorL2).apply_symm_apply G⟩
    · rintro ⟨G, hG, rfl⟩
      simpa only [Set.mem_preimage, Set.mem_Iic, LinearEquiv.symm_apply_apply] using (show fieldEnergy F G ≤ r from hG)
  rw [heq, himage]
  exact isClosed_closure

end Geo05
