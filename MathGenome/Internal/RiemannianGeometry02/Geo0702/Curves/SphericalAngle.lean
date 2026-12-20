import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curves.SphericalAngle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter
open scoped RealInnerProductSpace Topology

namespace Geo0702.Curves.SphericalAngle

local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem scaled_inner_abs_lt_one {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) : |r * ⟪a, b⟫| < 1 := by
  have h : |⟪a, b⟫| ≤ 1 := by simpa [ha, hb] using abs_real_inner_le_norm a b
  rw [abs_mul, abs_of_pos hr]
  exact (mul_le_of_le_one_right hr.le h).trans_lt hr₁

private theorem one_sub_sq_pos {x : ℝ} (hx : |x| < 1) : 0 < 1 - x ^ 2 := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hx
  nlinarith [mul_pos (sub_pos.mpr hhi) (show 0 < 1 + x by linarith)]

-- Project the fixed vector to the tangent plane at the moving unit vector.
private theorem regularized_angle_derivative_le {a b w : E}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hw : ⟪b, w⟫ = 0)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    -(1 / Real.sqrt (1 - (r * ⟪a, b⟫) ^ 2)) * (r * ⟪a, w⟫) ≤ ‖w‖ := by
  let c : ℝ := ⟪a, b⟫
  let p : E := a - c • b
  have hproj : ⟪p, w⟫ = ⟪a, w⟫ := by simp [p, inner_sub_left, real_inner_smul_left, hw]
  have hproj_sq : ‖p‖ ^ 2 = 1 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [p, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, ha, hb, real_inner_comm a b]
    change (1 : ℝ) ^ 2 - c * c - (c * c - c * (c * 1 ^ 2)) = 1 - c ^ 2
    ring
  have hpositive : 0 < 1 - (r * c) ^ 2 :=
    one_sub_sq_pos (scaled_inner_abs_lt_one ha hb hr hr₁)
  have hrsq : r ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr₁.le)]
  have hsqrt : 0 < Real.sqrt (1 - (r * c) ^ 2) := Real.sqrt_pos.2 hpositive
  have hplen : r * ‖p‖ ≤ Real.sqrt (1 - (r * c) ^ 2) := by
    apply le_of_sq_le_sq _ hsqrt.le
    rw [Real.sq_sqrt hpositive.le, mul_pow, hproj_sq, mul_pow]
    linarith
  have hwbound : -⟪a, w⟫ ≤ ‖p‖ * ‖w‖ := by
    rw [← hproj]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm p w)
  change -(1 / Real.sqrt (1 - (r * c) ^ 2)) * (r * ⟪a, w⟫) ≤ ‖w‖
  rw [neg_mul, div_mul_eq_mul_div, one_mul, ← neg_div]
  apply (div_le_iff₀ hsqrt).2
  calc
    -(r * ⟪a, w⟫) = r * -⟪a, w⟫ := by ring
    _ ≤ r * (‖p‖ * ‖w‖) := mul_le_mul_of_nonneg_left hwbound hr.le
    _ = ‖w‖ * (r * ‖p‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hplen (norm_nonneg w)

theorem angle_le_integral_speed : Spec.AngleLeIntegralSpeed := by
  intro T u v huv hT hunit
  have hu : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have hv : v ∈ Icc u v := ⟨huv, le_rfl⟩
  have hau : ‖T u‖ = 1 := hunit u hu
  rcases huv.eq_or_lt with rfl | huv'
  · simp [hau]
  let V := derivWithin T (Icc u v)
  have huniq := uniqueDiffOn_Icc huv'
  have hV : ContinuousOn V (Icc u v) := hT.continuousOn_derivWithin huniq le_rfl
  have hd (t : ℝ) (ht : t ∈ Icc u v) : HasDerivWithinAt T (V t) (Icc u v) t :=
    (hT.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hortho (t : ℝ) (ht : t ∈ Icc u v) : ⟪T t, V t⟫ = 0 := by
    have hself : HasDerivWithinAt (fun x => ⟪T x, T x⟫) 0 (Icc u v) t :=
      (hasDerivWithinAt_const t (Icc u v) (1 : ℝ)).congr_of_mem
        (fun x hx => by simp [hunit x hx]) ht
    have heq := ((hd t ht).inner ℝ (hd t ht)).derivWithin (huniq t ht)
    rw [hself.derivWithin (huniq t ht), real_inner_comm (T t) (V t)] at heq
    linarith
  have hregularized (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) :
      Real.arccos (r * ⟪T u, T v⟫) - Real.arccos r ≤
        (∫ t in u..v, ‖V t‖) := by
    let z : ℝ → ℝ := fun t => r * ⟪T u, T t⟫
    let f : ℝ → ℝ := fun t => Real.arccos (z t)
    let g : ℝ → ℝ := fun t =>
      -(1 / Real.sqrt (1 - (z t) ^ 2)) * (r * ⟪T u, V t⟫)
    have hz : ContinuousOn z (Icc u v) :=
      continuousOn_const.mul (continuousOn_const.inner hT.continuousOn)
    have hzrange (t : ℝ) (ht : t ∈ Icc u v) : |z t| < 1 :=
      scaled_inner_abs_lt_one hau (hunit t ht) hr hr₁
    have hden (t : ℝ) (ht : t ∈ Icc u v) : Real.sqrt (1 - (z t) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.2 (one_sub_sq_pos (hzrange t ht))).ne'
    have hg : ContinuousOn g (Icc u v) :=
      ((continuousOn_const.div ((continuousOn_const.sub (hz.pow 2)).sqrt) hden).neg).mul
        (continuousOn_const.mul (continuousOn_const.inner hV))
    have hgi : IntervalIntegrable g MeasureTheory.volume u v := hg.intervalIntegrable_of_Icc huv
    have hFTC : (∫ t in u..v, g t) = f v - f u := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
        (Real.continuous_arccos.comp_continuousOn hz) ?_ hgi
      intro t ht
      have ht' := Ioo_subset_Icc_self ht
      obtain ⟨hlo, hhi⟩ := abs_lt.mp (hzrange t ht')
      have hinner := (hasDerivWithinAt_const t (Icc u v) (T u)).inner ℝ (hd t ht')
      have hzd : HasDerivWithinAt z (r * ⟪T u, V t⟫) (Icc u v) t := by
        simpa only [inner_zero_left, add_zero] using hinner.const_mul r
      have hfd : HasDerivWithinAt f (g t) (Icc u v) t :=
        (Real.hasDerivAt_arccos hlo.ne' hhi.ne).comp_hasDerivWithinAt t hzd
      exact hfd.hasDerivAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
    have hbound := intervalIntegral.integral_mono_on huv hgi
      (hV.norm.intervalIntegrable_of_Icc huv)
      (fun t ht => regularized_angle_derivative_le hau (hunit t ht) (hortho t ht) hr hr₁)
    rw [hFTC] at hbound
    simpa [f, z, real_inner_self_eq_norm_sq, hau] using hbound
  have hlim : Tendsto (fun r : ℝ => Real.arccos (r * ⟪T u, T v⟫) - Real.arccos r)
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.arccos ⟪T u, T v⟫)) := by
    have hcont : Continuous (fun r : ℝ =>
        Real.arccos (r * ⟪T u, T v⟫) - Real.arccos r) :=
      (Real.continuous_arccos.comp (continuous_id.mul continuous_const)).sub Real.continuous_arccos
    simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  exact le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact hregularized r hr.1 hr.2)

end Geo0702.Curves.SphericalAngle
