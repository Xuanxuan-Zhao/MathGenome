import MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.CurvedPhaseData
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Gradient separation and the uniform sublevel estimate for a definite Hessian. -/

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace AN06.Oscillation

open AN06.Fourier

variable {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {c : ℝ}

/-- A uniformly definite Hessian separates the gradients at two points of the patch. -/
theorem translatedGradient_norm_sub_lower_bound (_hd : 0 < d)
    (hU : IsOpen U) (hconv : Convex ℝ U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hdef : HasDefiniteHessian U φ c) (v : Euclidean d)
    {x y : Euclidean d} (hx : x ∈ U) (hy : y ∈ U) :
    c * ‖x - y‖ ≤ ‖translatedGradient U φ v x - translatedGradient U φ v y‖ := by
  by_cases heq : x = y
  · simp [heq]
  let w := x - y
  let p : ℝ → Euclidean d := AffineMap.lineMap y x
  have hp {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ U := hconv.lineMap_mem hy hx ht
  let D := fderivWithin ℝ φ U
  have hD : ContDiffOn ℝ 1 D U := hφ.fderivWithin hU.uniqueDiffOn (by simp)
  let f : ℝ → ℝ := fun t => D (p t) w
  have hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (hessian U φ (p t) w w) t := by
    intro t ht
    have hpt : HasDerivAt p w t := by
      have hp_eq : p = fun s : ℝ => s • w + y :=
        funext fun s => AffineMap.lineMap_apply_module' y x s
      rw [hp_eq]
      simpa only [id_eq, one_smul] using
        (((hasDerivAt_id t).smul_const w).add_const y)
    have hDt : HasFDerivAt D (fderivWithin ℝ D U (p t)) (p t) :=
      ((hD.differentiableOn (by simp)) _ (hp ht)).hasFDerivWithinAt.hasFDerivAt
        (hU.mem_nhds (hp ht))
    simpa [f, hessian, Specs.AN06.Oscillation.hessian, bilinearIteratedFDerivWithinTwo, D] using
      (hDt.comp_hasDerivAt t hpt).clm_apply (hasDerivAt_const t w)
  have hfc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hmean⟩ := exists_hasDerivAt_eq_slope f
    (fun t => hessian U φ (p t) w w) zero_lt_one hfc
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
  have hdiff : translatedGradient U φ v x - translatedGradient U φ v y =
      gradientWithin φ U x - gradientWithin φ U y := by
    change gradientWithin φ U x + v - (gradientWithin φ U y + v) = _
    exact add_sub_add_right_eq_sub _ _ _
  have hpair : hessian U φ (p t) w w =
      ⟪translatedGradient U φ v x - translatedGradient U φ v y, w⟫_ℝ := by
    simpa [f, p, D, hdiff, inner_sub_left] using hmean
  have habs : c * ‖w‖ ^ 2 ≤ |hessian U φ (p t) w w| := by
    rcases hdef.2 with hpos | hneg
    · exact (hpos _ (hp (Ioo_subset_Icc_self ht)) _).trans (le_abs_self _)
    · exact (hneg _ (hp (Ioo_subset_Icc_self ht)) _).trans (neg_le_abs _)
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  refine le_of_mul_le_mul_right ?_ hnorm
  calc
    (c * ‖w‖) * ‖w‖ = c * ‖w‖ ^ 2 := by rw [pow_two, mul_assoc]
    _ ≤ |hessian U φ (p t) w w| := habs
    _ ≤ ‖translatedGradient U φ v x - translatedGradient U φ v y‖ * ‖w‖ := by
      rw [hpair]
      exact abs_real_inner_le_norm _ _

/-- The translated gradient sublevel set has volume bounded by a dimensional constant times
`(r / c) ^ d`, where `c` is the uniform Hessian bound. -/
theorem translatedGradient_sublevel_volume (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {c : ℝ},
        IsOpen U → Convex ℝ U → ContDiffOn ℝ ∞ φ U → HasDefiniteHessian U φ c →
        ∀ (v : Euclidean d) {r : ℝ}, 0 < r →
          (volume : Measure (Euclidean d)) {x | x ∈ U ∧ ‖translatedGradient U φ v x‖ ≤ r}
            ≤ ENNReal.ofReal (C * (r / c) ^ d) := by
  let B := (volume : Measure (Euclidean d)) (Metric.closedBall 0 2)
  have hBfin : B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hBpos : 0 < B :=
    Metric.measure_closedBall_pos volume (0 : Euclidean d) (by norm_num)
  refine ⟨B.toReal, ENNReal.toReal_pos hBpos.ne' hBfin, ?_⟩
  intro U φ c hU hconv hφ hdef v r hr
  let S := {x | x ∈ U ∧ ‖translatedGradient U φ v x‖ ≤ r}
  change volume S ≤ ENNReal.ofReal (B.toReal * (r / c) ^ d)
  rcases S.eq_empty_or_nonempty with hS | ⟨y, hy⟩
  · rw [hS, measure_empty]
    exact zero_le
  have hrad : 0 < r / c := div_pos hr hdef.1
  have hsubset : S ⊆ Metric.closedBall y (r / c * 2) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, mul_comm (r / c) 2, ← mul_div_assoc,
      le_div_iff₀ hdef.1, mul_comm ‖x - y‖ c, two_mul]
    calc
      c * ‖x - y‖ ≤ ‖translatedGradient U φ v x - translatedGradient U φ v y‖ :=
        translatedGradient_norm_sub_lower_bound hd hU hconv hφ hdef v hx.1 hy.1
      _ ≤ ‖translatedGradient U φ v x‖ + ‖translatedGradient U φ v y‖ := norm_sub_le _ _
      _ ≤ r + r := add_le_add hx.2 hy.2
  calc
    volume S ≤ volume (Metric.closedBall y (r / c * 2)) := measure_mono hsubset
    _ = ENNReal.ofReal ((r / c) ^ d) * B := by
      simpa [B, Euclidean] using
        Measure.addHaar_closedBall_mul_of_pos (volume : Measure (Euclidean d)) y hrad 2
    _ = ENNReal.ofReal (B.toReal * (r / c) ^ d) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hBfin, mul_comm]

end AN06.Oscillation
