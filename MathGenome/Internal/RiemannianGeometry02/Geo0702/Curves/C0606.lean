import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curves.C0606
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curves.SphericalAngle
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0108
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Curves.SphericalAngle
open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace Geo0702.Curves.C0606

open _root_.Specs.Geo0701.SpaceCurveData

private abbrev E := EuclideanSpace ℝ (Fin 3)

private theorem inner_add_pos_of_angle_sum_lt_pi {x y z : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h : Real.arccos ⟪x, z⟫ + Real.arccos ⟪y, z⟫ < Real.pi) :
    0 < ⟪x + y, z⟫ := by
  have bounds {v : E} (hv : ‖v‖ = 1) : |⟪v, z⟫| ≤ 1 := by
    simpa only [hv, hz, mul_one] using abs_real_inner_le_norm v z
  have hx' := abs_le.mp (bounds hx)
  have hy' := abs_le.mp (bounds hy)
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg ⟪x, z⟫)
    (sub_le_self _ (Real.arccos_nonneg ⟪y, z⟫))
    (show Real.arccos ⟪x, z⟫ < Real.pi - Real.arccos ⟪y, z⟫ by linarith)
  rw [Real.cos_pi_sub, Real.cos_arccos hx'.1 hx'.2, Real.cos_arccos hy'.1 hy'.2] at hcos
  rw [inner_add_left]
  linarith

private theorem spherical_length_lower_bound
    (angle_le : SphericalAngle.Spec.AngleLeIntegralSpeed)
    {T : ℝ → E} {a b : ℝ} (hab : a < b)
    (hT : ContDiff ℝ 1 T) (hunit : ∀ t, ‖T t‖ = 1) (hclosed : T b = T a)
    {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ t, 0 < w t)
    (hmean : (∫ t in a..b, w t • T t) = 0) :
    2 * Real.pi ≤ ∫ t in a..b, ‖deriv T t‖ := by
  let f : ℝ → ℝ := fun t => ‖deriv T t‖
  let L : ℝ → ℝ := fun t => ∫ r in a..t, f r
  change 2 * Real.pi ≤ L b
  by_contra! hshort
  have hf : Continuous f := (hT.continuous_deriv (by simp)).norm
  have hL : Continuous L :=
    intervalIntegral.continuous_primitive (fun u v => hf.intervalIntegrable u v) a
  have hLa : L a = 0 := intervalIntegral.integral_same
  have hLb : 0 ≤ L b := intervalIntegral.integral_nonneg hab.le fun _ _ => norm_nonneg _
  obtain ⟨m, hm, hhalf⟩ := intermediate_value_Icc hab.le hL.continuousOn
    (show L b / 2 ∈ Icc (L a) (L b) from ⟨by linarith, by linarith⟩)
  have angle_bound {u v : ℝ} (huv : u ≤ v) :
      Real.arccos ⟪T u, T v⟫ ≤ ∫ t in u..v, f t := by
    rcases huv.eq_or_lt with rfl | hlt
    · simp [hunit]
    · refine (angle_le T u v hlt.le hT.contDiffOn (fun t _ => hunit t)).trans_eq ?_
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hlt.le]
      intro t ht
      change ‖derivWithin T (Icc u v) t‖ = ‖deriv T t‖
      rw [((hT.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc hlt t ht)]
  have paired_pos (t : ℝ) (ht : t ∈ Icc a b) : 0 < ⟪T a + T m, T t⟫ := by
    apply inner_add_pos_of_angle_sum_lt_pi (hunit a) (hunit m) (hunit t)
    rcases le_total t m with htm | hmt
    · have hfirst := angle_bound ht.1
      have hsecond := angle_bound htm
      rw [real_inner_comm (T m) (T t)] at hsecond
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf.intervalIntegrable a t) (hf.intervalIntegrable t m)
      change (∫ r in a..t, f r) + (∫ r in t..m, f r) = L m at hadd
      linarith
    · have hfirst := angle_bound ht.2
      rw [hclosed, real_inner_comm (T a) (T t)] at hfirst
      have hsecond := angle_bound hmt
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf.intervalIntegrable a m) (hf.intervalIntegrable m t)
      have hadd' := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf.intervalIntegrable a t) (hf.intervalIntegrable t b)
      change L m + (∫ r in m..t, f r) = L t at hadd
      change L t + (∫ r in t..b, f r) = L b at hadd'
      linarith
  let pairing : E →L[ℝ] ℝ := innerSL ℝ (T a + T m)
  have hwT : Continuous (fun t => w t • T t) := hw.smul hT.continuous
  have pos (t : ℝ) (ht : t ∈ Icc a b) : 0 < pairing (w t • T t) := by
    change 0 < ⟪T a + T m, w t • T t⟫
    rw [real_inner_smul_right]
    exact mul_pos (hpos t) (paired_pos t ht)
  have hint : 0 < ∫ t in a..b, pairing (w t • T t) := intervalIntegral.integral_pos hab
    (pairing.continuous.comp hwT).continuousOn
    (fun t ht => (pos t ⟨ht.1.le, ht.2⟩).le)
    ⟨a, left_mem_Icc.mpr hab.le, pos a (left_mem_Icc.mpr hab.le)⟩
  rw [pairing.intervalIntegral_comp_comm (hwT.intervalIntegrable a b), hmean, map_zero] at hint
  exact lt_irrefl _ hint

/-- The conditional Fenchel proof from the bound on the endpoint angle of a
unit-vector curve. -/
theorem fenchel_total_curvature_bound_conditional
    (angle_le : SphericalAngle.Spec.AngleLeIntegralSpeed) :
    Spec.FenchelTotalCurvatureBound := by
  intro γ a P hP hper hγ hreg
  let b := a + P
  have hab : a < b := by dsimp [b]; linarith
  let w : ℝ → ℝ := speed univ γ
  let T : ℝ → E := Spec.unitTangent γ
  let e : Vec3 ≃L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  let Γ : ℝ → E := fun t => e (γ t)
  have hΓ : ContDiff ℝ ∞ Γ := e.toContinuousLinearMap.contDiff.comp hγ
  have hvel (t : ℝ) : deriv Γ t = e (deriv γ t) := by
    exact (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by simp) t).hasDerivAt).deriv
  have hpos (t : ℝ) : 0 < w t := hreg t (mem_univ t)
  have hw_eq (t : ℝ) : w t = ‖deriv Γ t‖ := by
    rw [hvel, ← Real.sqrt_sq (norm_nonneg (e (deriv γ t))),
      ← real_inner_self_eq_norm_sq]
    change Real.sqrt (dotProduct (derivWithin γ univ t) (derivWithin γ univ t)) =
      Real.sqrt ⟪e (deriv γ t), e (deriv γ t)⟫
    rw [derivWithin_univ]
    rfl
  have hΓ' : ContDiff ℝ 1 (deriv Γ) := (hΓ.of_le (show (1 : WithTop ℕ∞) + 1 ≤ ∞ by simp)).deriv'
  have hw_smooth : ContDiff ℝ 1 w := by
    rw [show w = fun t => ‖deriv Γ t‖ from funext hw_eq]
    exact contDiff_iff_contDiffAt.mpr fun t =>
      hΓ'.contDiffAt.norm ℝ (norm_pos_iff.mp (hw_eq t ▸ hpos t))
  have hT_eq (t : ℝ) : T t = (w t)⁻¹ • deriv Γ t := by
    rw [hvel]
    rfl
  have hT : ContDiff ℝ 1 T := by
    rw [show T = fun t => (w t)⁻¹ • deriv Γ t from funext hT_eq]
    exact (hw_smooth.inv fun t => (hpos t).ne').smul hΓ'
  have hunit (t : ℝ) : ‖T t‖ = 1 := by
    rw [hT_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos t)), ← hw_eq]
    exact inv_mul_cancel₀ (hpos t).ne'
  have hvel_period (t : ℝ) : deriv Γ (t + P) = deriv Γ t := by
    rw [← deriv_comp_add_const, show (fun x => Γ (x + P)) = Γ from
      funext fun x => congrArg e (hper x)]
  have hclosed : T b = T a := by
    simp only [hT_eq, hw_eq, b, hvel_period]
  have hmean : (∫ t in a..b, w t • T t) = 0 := by
    calc
      (∫ t in a..b, w t • T t) = ∫ t in a..b, deriv Γ t := by
        apply intervalIntegral.integral_congr
        intro t _
        change w t • T t = deriv Γ t
        rw [hT_eq, smul_smul, mul_inv_cancel₀ (hpos t).ne', one_smul]
      _ = Γ b - Γ a := intervalIntegral.integral_deriv_eq_sub
        (fun t _ => hΓ.differentiable (by simp) t) (hΓ'.continuous.intervalIntegrable a b)
      _ = 0 := sub_eq_zero.mpr (congrArg e (hper a))
  have harc : ∀ t, deriv (arcCoordinate univ γ 0) t = w t := by
    intro t
    have hI : IsDifferentiationInterval (univ : Set ℝ) := ⟨ordConnected_univ, by simp⟩
    exact (Geo0701.C0108.arc_length_and_frenet_reconstruction.1
      hI hγ.contDiffOn hreg (mem_univ 0) t (mem_univ t)).hasDerivAt (by simp) |>.deriv
  change (∫ t in a..b, Spec.absoluteCurvature γ t * w t) = _ ∧
    2 * Real.pi ≤ (∫ t in a..b, Spec.absoluteCurvature γ t * w t)
  have heq : (∫ t in a..b, Spec.absoluteCurvature γ t * w t) =
      ∫ t in a..b, ‖deriv T t‖ := by
    apply intervalIntegral.integral_congr
    intro t _
    change (‖deriv T t‖ / deriv (arcCoordinate univ γ 0) t) * w t = ‖deriv T t‖
    rw [harc, div_mul_cancel₀ _ (hpos t).ne']
  refine ⟨heq, ?_⟩
  rw [heq]
  exact spherical_length_lower_bound angle_le hab hT hunit hclosed
    hw_smooth.continuous hpos hmean

end Geo0702.Curves.C0606

theorem _root_.«Geo0702».«Curves».«C0606».«fenchel_total_curvature_bound» : _root_.«Geo0702».«Curves».«C0606».«Spec».«FenchelTotalCurvatureBound» :=
  @_root_.«Geo0702».«Curves».«C0606».«fenchel_total_curvature_bound_conditional» (@_root_.«Geo0702».«Curves».«SphericalAngle».«angle_le_integral_speed»)
