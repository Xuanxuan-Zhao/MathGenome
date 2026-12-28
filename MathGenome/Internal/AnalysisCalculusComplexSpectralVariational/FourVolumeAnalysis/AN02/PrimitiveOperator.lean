import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace FourVolumeAnalysis.AN02

/-- The primitive operator, characterized using every representative agreeing
with the input on the closed unit interval. -/
theorem existsPrimitiveOperator :
  ∃ V : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ),
    (∀ (v : C(unitInterval, ℝ)) (f : ℝ → ℝ), (∀ x : unitInterval, f x = v x) →
      ∀ t : unitInterval, V v t = ∫ x in (0 : ℝ)..(t : ℝ), f x) ∧
    (∀ (v : C(unitInterval, ℝ)) (s t : unitInterval),
      |V v t - V v s| ≤ |(t : ℝ) - (s : ℝ)| * ‖v‖) ∧
    ‖V‖ ≤ 1 := by

  let e : C(unitInterval, ℝ) → ℝ → ℝ :=
    fun v x => v (Set.projIcc 0 1 zero_le_one x)
  have he (v : C(unitInterval, ℝ)) : Continuous (e v) :=
    v.continuous.comp continuous_projIcc
  let P (v : C(unitInterval, ℝ)) (t : ℝ) := ∫ x in (0 : ℝ)..t, e v x
  have bound (v : C(unitInterval, ℝ)) (t s : ℝ) :
      |P v t - P v s| ≤ ‖v‖ * |t - s| := by
    unfold P
    rw [← Real.norm_eq_abs, intervalIntegral.integral_interval_sub_left
      ((he v).intervalIntegrable 0 t) ((he v).intervalIntegrable 0 s)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun x _ => v.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one x))
  have lip (v : C(unitInterval, ℝ)) : LipschitzWith ‖v‖₊ (P v) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro t s
    rw [Real.dist_eq, Real.dist_eq]
    exact bound v t s
  let L : C(unitInterval, ℝ) →ₗ[ℝ] C(unitInterval, ℝ) :=
    { toFun := fun v => ⟨fun t => P v t, (lip v).continuous.comp continuous_subtype_val⟩
      map_add' := by
        intro v w
        ext t
        exact intervalIntegral.integral_add ((he v).intervalIntegrable 0 (t : ℝ))
          ((he w).intervalIntegrable 0 (t : ℝ))
      map_smul' := by
        intro r v
        ext t
        exact intervalIntegral.integral_smul (a := 0) (b := (t : ℝ)) r (e v) }
  have hL (v : C(unitInterval, ℝ)) : ‖L v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change ‖P v t‖ ≤ ‖v‖
    have h := bound v t 0
    have hz : P v 0 = 0 := intervalIntegral.integral_same
    rw [hz, sub_zero, sub_zero, abs_of_nonneg t.property.1] at h
    rw [Real.norm_eq_abs]
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) t.property.2)
  refine ⟨L.mkContinuous 1 hL, ?_, ?_, L.mkContinuous_norm_le zero_le_one hL⟩
  · intro v f hf t
    change P v t = _
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le t.property.1] at hx
    have hx' : x ∈ unitInterval := ⟨hx.1, hx.2.trans t.property.2⟩
    unfold e
    rw [Set.projIcc_of_mem zero_le_one hx']
    exact (hf ⟨x, hx'⟩).symm
  · intro v s t
    rw [mul_comm]
    exact bound v t s

end FourVolumeAnalysis.AN02
