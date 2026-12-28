import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DRound
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointTopology.DRound
open scoped ContDiff
open Real intervalIntegral

/-- Integrate a smooth step and add its reflection. The offset makes the
two affine tails agree exactly with the absolute value. -/
private theorem roundedAbs (e : ℝ) (he : 0 < e) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ LipschitzWith 1 φ ∧
    ∀ w, |w| ≤ φ w ∧ φ w ≤ |w| + e ∧ |deriv φ w| ≤ 1 ∧
      (e ≤ |w| → φ w = |w|) := by
  let g := fun t : ℝ => smoothTransition (t / e)
  have hg : ContDiff ℝ ∞ g :=
    smoothTransition.contDiff.comp (contDiff_id.div_const e)
  have gc := hg.continuous
  let F := fun x : ℝ => ∫ t in (0 : ℝ)..x, g t
  have dF (x : ℝ) : HasDerivAt F (g x) x :=
    integral_hasDerivAt_right (gc.intervalIntegrable 0 x)
      gc.stronglyMeasurable.stronglyMeasurableAtFilter gc.continuousAt
  have hF : ContDiff ℝ ∞ F := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun x => (dF x).differentiableAt, ?_⟩
    rwa [show deriv F = g from funext fun x => (dF x).deriv]
  have left (x : ℝ) (hx : x ≤ 0) : F x = 0 := by
    have h : Set.EqOn g (fun _ => (0 : ℝ)) (Set.uIcc 0 x) := by
      rw [Set.uIcc_of_ge hx]
      exact fun t ht => smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg ht.2 he.le)
    unfold F
    rw [integral_congr h, integral_const, smul_zero]
  have right (x : ℝ) (hx : e ≤ x) : F x = F e + (x - e) := by
    have h : Set.EqOn g (fun _ => (1 : ℝ)) (Set.uIcc e x) := by
      rw [Set.uIcc_of_le hx]
      exact fun t ht => smoothTransition.one_of_one_le ((one_le_div he).2 ht.1)
    unfold F
    rw [← integral_add_adjacent_intervals (gc.intervalIntegrable 0 e)
      (gc.intervalIntegrable e x), integral_congr h, integral_const, smul_eq_mul, mul_one]
  let φ := fun x : ℝ => F x + F (-x) + (e - F e)
  have hs : ContDiff ℝ ∞ φ :=
    (hF.add (hF.comp contDiff_id.neg)).add contDiff_const
  have bd (x : ℝ) : |deriv φ x| ≤ 1 := by
    have d : HasDerivAt φ (g x + g (-x) * -1) x :=
      ((dF x).add ((dF (-x)).comp x (hasDerivAt_id' x).neg)).add_const _
    rw [d.deriv, abs_le]
    unfold g
    constructor <;> linarith [smoothTransition.nonneg (x / e),
      smoothTransition.le_one (x / e), smoothTransition.nonneg (-x / e),
      smoothTransition.le_one (-x / e)]
  have lip : LipschitzWith 1 φ := by
    apply lipschitzWith_of_nnnorm_deriv_le (hs.differentiable (by simp))
    intro x
    change ‖deriv φ x‖ ≤ (1 : ℝ)
    simpa only [Real.norm_eq_abs] using bd x
  have pos (x : ℝ) (hx : 0 ≤ x) : x ≤ φ x ∧ φ x ≤ x + e ∧ (e ≤ x → φ x = x) := by
    have tail (t : ℝ) (ht : e ≤ t) : φ t = t := by
      unfold φ
      rw [right t ht, left (-t) (by linarith)]
      ring
    rcases le_total e x with h | h
    · rw [tail x h]
      exact ⟨le_rfl, by linarith, fun _ => rfl⟩
    have hdist := lip.dist_le_mul e x
    rw [Real.dist_eq, Real.dist_eq, tail e le_rfl, NNReal.coe_one, one_mul,
      abs_of_nonneg (sub_nonneg.mpr h)] at hdist
    refine ⟨by linarith [(abs_le.mp hdist).2], ?_, fun ht => tail _ ht⟩
    have hm : F x ≤ F e := by
      unfold F
      rw [← integral_add_adjacent_intervals (gc.intervalIntegrable 0 x)
        (gc.intervalIntegrable x e)]
      exact le_add_of_nonneg_right (integral_nonneg h fun t _ => smoothTransition.nonneg _)
    unfold φ
    rw [left (-x) (by linarith)]
    linarith
  refine ⟨φ, hs, lip, fun w => ?_⟩
  have ev : φ |w| = φ w := by
    rcases le_total 0 w with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      unfold φ
      rw [neg_neg, add_comm (F (-w))]
  have hw := pos |w| (abs_nonneg w)
  rw [ev] at hw
  exact ⟨hw.1, hw.2.1, bd w, hw.2.2⟩

/-- Smooth absolute value and associated regularized maximum for product coordinates. -/
theorem exists_rounding : Rounding := by
  intro e he
  obtain ⟨φ, hs, lip, h⟩ := roundedAbs e he
  refine ⟨φ, hs, lip, h, ?_, ?_⟩
  · exact ((contDiff_fst.add contDiff_snd).add
      (hs.comp (contDiff_fst.sub contDiff_snd))).div_const 2
  intro u v
  obtain ⟨hl, hu, hb, ht⟩ := h (u - v)
  have hm : 2 * max u v = u + v + |u - v| := by
    rcases le_total u v with huv | huv
    · rw [max_eq_right huv, abs_of_nonpos (sub_nonpos.mpr huv)]
      ring
    · rw [max_eq_left huv, abs_of_nonneg (sub_nonneg.mpr huv)]
      ring
  have d := (hs.differentiable (by simp) (u - v)).hasDerivAt
  have du : HasDerivAt (fun x => smoothMax φ x v)
      ((1 + deriv φ (u - v) * 1) / 2) u :=
    (((hasDerivAt_id' u).add_const v).add
      (d.comp u ((hasDerivAt_id' u).sub_const v))).div_const 2
  have dv : HasDerivAt (smoothMax φ u)
      ((1 + deriv φ (u - v) * -1) / 2) v :=
    (((hasDerivAt_id' v).const_add u).add
      (d.comp v ((hasDerivAt_id' v).const_sub u))).div_const 2
  rw [du.deriv, dv.deriv]
  obtain ⟨hmin, hmax⟩ := abs_le.mp hb
  unfold smoothMax
  refine ⟨by linarith, by linarith, fun hh => by linarith [ht hh],
    by linarith, by linarith, by ring⟩

end JointTopology.DRound
