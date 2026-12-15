import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApInverseCounterexample
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

namespace OrdinaryV89.ApInverseCounterexample

open Filter Set
open scoped Topology

noncomputable def exampleMap : ℝ → ℝ :=
  Specs.OrdinaryV89.ApInverseCounterexample.functionValue

private lemma exampleMap_formula (x : ℝ) :
    exampleMap x = x + x ^ 2 * Real.sin (1 / x ^ 2) := by
  by_cases hx : x = 0
  · simp [exampleMap, Specs.OrdinaryV89.ApInverseCounterexample.functionValue, hx]
  · simp [exampleMap, Specs.OrdinaryV89.ApInverseCounterexample.functionValue, hx]

private lemma hasDerivAt_zero : HasDerivAt exampleMap 1 0 := by
  apply HasDerivAt.of_isLittleO
  refine Asymptotics.IsLittleO.of_bound ?_
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with x hx
  have hxc : |x| < c := by simpa [Real.dist_eq] using hx
  have hzero : exampleMap 0 = 0 := by rw [exampleMap_formula]; simp
  simp only [hzero, sub_zero, smul_eq_mul, mul_one, exampleMap_formula,
    add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |x| ^ 2 * |Real.sin (1 / x ^ 2)| ≤ |x| ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (sq_nonneg _)
    _ ≤ c * |x| := by
      simpa only [pow_two, mul_one] using
        mul_le_mul_of_nonneg_right hxc.le (abs_nonneg x)

private lemma hasDerivAt_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt exampleMap
      (1 + 2 * x * Real.sin (1 / x ^ 2) - (2 / x) * Real.cos (1 / x ^ 2)) x := by
  have hId : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hSquare : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hId.fun_pow 2
  have hInv := (hasDerivAt_const x (1 : ℝ)).fun_div hSquare (pow_ne_zero 2 hx)
  have h := hId.fun_add (hSquare.fun_mul hInv.sin)
  rw [show exampleMap = fun t => t + t ^ 2 * Real.sin (1 / t ^ 2) from
    funext exampleMap_formula]
  convert h using 1
  field_simp
  ring

private lemma continuous_exampleMap : Continuous exampleMap := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact hasDerivAt_zero.continuousAt
  · exact (hasDerivAt_of_ne_zero hx).continuousAt

private lemma derivative_at_inverse_sqrt (n : ℕ) (hn : (0 : ℝ) < n * Real.pi) :
    let x := (Real.sqrt (n * Real.pi))⁻¹
    deriv exampleMap x = 1 - (2 / x) * (-1) ^ n := by
  dsimp
  let x := (Real.sqrt (n * Real.pi))⁻¹
  change deriv exampleMap x = 1 - (2 / x) * (-1) ^ n
  have hx : 0 < x := inv_pos.mpr (Real.sqrt_pos.2 hn)
  have harg : 1 / x ^ 2 = (n : ℝ) * Real.pi := by
    change 1 / ((Real.sqrt (n * Real.pi))⁻¹) ^ 2 = (n : ℝ) * Real.pi
    rw [inv_pow, Real.sq_sqrt hn.le, one_div, inv_inv]
  rw [(hasDerivAt_of_ne_zero hx.ne').deriv, harg, Real.sin_nat_mul_pi,
    Real.cos_nat_mul_pi, mul_zero, add_zero]

private lemma derivative_signs {r : ℝ} (hr : 0 < r) :
    (∃ x ∈ Ioo 0 r, deriv exampleMap x < 0) ∧
    (∃ y ∈ Ioo 0 r, 0 < deriv exampleMap y) := by
  let s := min r 1
  have hs : 0 < s := lt_min hr zero_lt_one
  obtain ⟨m, hm⟩ := exists_nat_gt (s⁻¹ ^ 2 / Real.pi)
  have hm' : s⁻¹ ^ 2 < (m : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).1 hm
  have witnesses (n : ℕ) (hn : m ≤ n) :
      ∃ x ∈ Ioo 0 s, deriv exampleMap x = 1 - (2 / x) * (-1) ^ n := by
    have hlarge : s⁻¹ ^ 2 < (n : ℝ) * Real.pi :=
      hm'.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) Real.pi_pos.le)
    have hpos : 0 < (n : ℝ) * Real.pi := (sq_nonneg _).trans_lt hlarge
    have hroot : 0 < Real.sqrt (n * Real.pi) := Real.sqrt_pos.2 hpos
    refine ⟨(Real.sqrt (n * Real.pi))⁻¹, ⟨inv_pos.mpr hroot, ?_⟩,
      derivative_at_inverse_sqrt n hpos⟩
    exact (inv_lt_comm₀ hroot hs).2 (Real.lt_sqrt_of_sq_lt hlarge)
  obtain ⟨x, hx, hdx⟩ := witnesses (2 * m) (by omega)
  obtain ⟨y, hy, hdy⟩ := witnesses (2 * m + 1) (by omega)
  have hx1 : x < 1 := hx.2.trans_le (min_le_right _ _)
  have htwo : 1 < 2 / x := (lt_div_iff₀ hx.1).2 (by linarith)
  constructor
  · refine ⟨x, ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩, ?_⟩
    rw [hdx, pow_mul]
    norm_num
    linarith
  · refine ⟨y, ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩, ?_⟩
    rw [hdy, pow_succ, pow_mul]
    norm_num
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) hy.1]

private lemma not_injOn_nhds {U : Set ℝ} (hU : U ∈ 𝓝 0) : ¬ InjOn exampleMap U := by
  intro hinj
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hU
  obtain ⟨⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩⟩ := derivative_signs hb
  have hx' : x ∈ Ioo a b := ⟨ha.trans hx.1, hx.2⟩
  have hy' : y ∈ Ioo a b := ⟨ha.trans hy.1, hy.2⟩
  rcases continuous_exampleMap.continuousOn.strictMonoOn_of_injOn_Ioo
      (ha.trans hb) (hinj.mono hsub) with hmono | hanti
  · have h := hmono.monotoneOn.derivWithin_nonneg (x := x)
    rw [derivWithin_of_isOpen isOpen_Ioo hx'] at h
    exact hdx.not_ge h
  · have h := hanti.antitoneOn.derivWithin_nonpos (x := y)
    rw [derivWithin_of_isOpen isOpen_Ioo hy'] at h
    exact hdy.not_ge h

/-- The example map has derivative one at zero and is noninjective on every
neighborhood of zero. Its derivative takes both signs arbitrarily close to zero. -/
theorem inverse_counterexample :
    Continuous exampleMap ∧
    HasDerivAt exampleMap 1 0 ∧
    (∀ ε : ℝ, 0 < ε →
      (∃ x : ℝ, 0 < |x| ∧ |x| < ε ∧ deriv exampleMap x < 0) ∧
      (∃ y : ℝ, 0 < |y| ∧ |y| < ε ∧ 0 < deriv exampleMap y)) ∧
    (∀ U : Set ℝ, U ∈ 𝓝 0 → ¬ InjOn exampleMap U) := by
  refine ⟨continuous_exampleMap, hasDerivAt_zero, ?_, fun U => not_injOn_nhds (U := U)⟩
  intro ε hε
  obtain ⟨⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩⟩ := derivative_signs hε
  exact ⟨⟨x, by rw [abs_of_pos hx.1]; exact ⟨hx.1, hx.2, hdx⟩⟩,
    ⟨y, by rw [abs_of_pos hy.1]; exact ⟨hy.1, hy.2, hdy⟩⟩⟩

end OrdinaryV89.ApInverseCounterexample
