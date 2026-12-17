import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EulerDistance
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BoundedSeparation
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

namespace ComplexShiftLimits

open BoundedSeparationSpec EulerDistanceSpec

private theorem twist_sub_mul (t u : ℝ) (n : ℕ) :
    ShiftSpec.twist (t - u) n * ShiftSpec.twist u n = ShiftSpec.twist t n := by
  change Circle.exp ((t - u) * Real.log (n : ℝ)) * Circle.exp (u * Real.log (n : ℝ)) =
    Circle.exp (t * Real.log (n : ℝ))
  rw [← Circle.exp_add]
  congr 1
  ring

private theorem delta_twist_sub (N : ℕ) (t u : ℝ) :
    ShiftSpec.delta N (ShiftSpec.twist (t - u)) 1 =
      ShiftSpec.delta N (ShiftSpec.twist t) (ShiftSpec.twist u) := by
  unfold ShiftSpec.delta ShiftLimits.Phase.delta
  apply Finset.sum_congr rfl
  intro n _
  change ‖(ShiftSpec.twist (t - u) n : ℂ) - 1‖ ^ 2 / (n : ℝ) =
    ‖(ShiftSpec.twist t n : ℂ) - (ShiftSpec.twist u n : ℂ)‖ ^ 2 / (n : ℝ)
  have h := congrArg (fun z : Circle => (z : ℂ)) (twist_sub_mul t u n)
  change (ShiftSpec.twist (t - u) n : ℂ) * (ShiftSpec.twist u n : ℂ) =
    (ShiftSpec.twist t n : ℂ) at h
  have hsub : ((ShiftSpec.twist (t - u) n : ℂ) - 1) * (ShiftSpec.twist u n : ℂ) =
      (ShiftSpec.twist t n : ℂ) - (ShiftSpec.twist u n : ℂ) := by
    rw [sub_mul, one_mul, h]
  rw [← hsub, norm_mul, Circle.norm_coe, mul_one]

theorem boundedFrequencySeparation : boundedFrequencySeparationStatement := by
  intro C hC
  obtain ⟨c, hc, hlower⟩ := distanceSeriesComparison.1 C hC
  let R : ℝ := (Real.log 3)⁻¹ + C
  obtain ⟨B, hB⟩ := (isCompact_closedBall (1 : ℂ) R).bddAbove_image
    differentiable_riemannZeta₁.continuous.norm.continuousOn
  refine ⟨max B 0 / c, div_nonneg (le_max_right B 0) hc.le, ?_⟩
  intro x t hx ht hdist
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogs : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogx : 0 < Real.log x := hlog3.trans_le hlogs
  have hsig : 1 < sigma x := lt_add_of_pos_right _ (inv_pos.mpr hlogx)
  have hl := hlower x hx 1 t (by
    unfold ShiftSpec.delta ShiftLimits.Phase.delta at hdist ⊢
    simpa only [norm_sub_rev (↑((1 : ShiftSpec.Phase) _) : ℂ)] using hdist)
  rw [phaseSeries_one_eq_zeta t hsig] at hl
  let s : ℂ := (sigma x : ℂ) + t * Complex.I
  change c * Real.log x ≤ ‖riemannZeta s‖ at hl
  have hs_sub : s - 1 = (((Real.log x)⁻¹ : ℝ) : ℂ) + t * Complex.I := by
    simp only [s, sigma, Complex.ofReal_add, Complex.ofReal_one]
    ring
  have hs_ball : s ∈ Metric.closedBall (1 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_eq_norm, hs_sub]
    calc
      ‖(((Real.log x)⁻¹ : ℝ) : ℂ) + t * Complex.I‖ ≤
          ‖(((Real.log x)⁻¹ : ℝ) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = (Real.log x)⁻¹ + |t| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlogx)]
      _ ≤ R := add_le_add (inv_anti₀ hlog3 hlogs) ht
  have hs_ne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
    linarith
  have him : |t| ≤ ‖s - 1‖ := by
    simpa [hs_sub, Complex.mul_im] using Complex.abs_im_le_norm (s - 1)
  have hzeta : (s - 1) * riemannZeta s = riemannZeta₁ s := by
    rw [riemannZeta_eq_inv_sub_mul hs_ne, ← mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr hs_ne), one_mul]
  apply (le_div_iff₀ hc).mpr
  calc
    (|t| * Real.log x) * c = |t| * (c * Real.log x) := by ring
    _ ≤ |t| * ‖riemannZeta s‖ := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
    _ ≤ ‖s - 1‖ * ‖riemannZeta s‖ := mul_le_mul_of_nonneg_right him (norm_nonneg _)
    _ = ‖riemannZeta₁ s‖ := by rw [← norm_mul, hzeta]
    _ ≤ B := hB (Set.mem_image_of_mem _ hs_ball)
    _ ≤ max B 0 := le_max_left _ _

theorem fixedFrequencyUniqueness : fixedFrequencyUniquenessStatement := by
  intro t u
  rintro ⟨D, hD⟩
  let C := max |t - u| D
  obtain ⟨K, _, hsep⟩ := boundedFrequencySeparation C
    ((abs_nonneg _).trans (le_max_left _ _))
  by_contra hne
  have hp : 0 < |t - u| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let y := (K + 1) / |t - u|
  let x := max 3 (Real.exp y)
  have hx : 3 ≤ x := le_max_left _ _
  have hd : ShiftSpec.delta ⌊x⌋₊ (ShiftSpec.twist (t - u)) 1 ≤ C := by
    rw [delta_twist_sub]
    exact (hD _).trans (le_max_right _ _)
  have hu := hsep x (t - u) hx (le_max_left _ _) hd
  have hlo : y ≤ Real.log x := by
    rw [← Real.log_exp y]
    exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have h := (div_le_iff₀ hp).mp hlo
  rw [mul_comm] at h
  linarith

end ComplexShiftLimits
