import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.WeightedNorm
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ShrinkingCutoff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace FourVolumes.EQ01.Weighted

private def kernel (q : Params) (x : ℝ) : ℝ≥0∞ :=
  (Ioo (0:ℝ) 2).indicator (fun y => ENNReal.ofReal (y ^ (q.p - (1 + q.k*q.p)))) x +
  (Ioi (1:ℝ)).indicator (fun y => ENNReal.ofReal (y ^ (-(1 + q.k*q.p)))) x

private lemma km (q : Params) : Measurable (kernel q) := by
  unfold kernel
  exact (Measurable.indicator (by fun_prop) measurableSet_Ioo).add
    (Measurable.indicator (by fun_prop) measurableSet_Ioi)

private lemma kfin (q : Params) : (∫⁻ x, kernel q x) < ⊤ := by
  have hp : 0 < q.p := lt_trans zero_lt_one q.hp
  unfold kernel
  rw [lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioo),
    lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioi]
  apply ENNReal.add_lt_top.mpr
  constructor
  · have h := (intervalIntegral.integrableOn_Ioo_rpow_iff
      (s := q.p - (1 + q.k*q.p)) (show (0:ℝ) < 2 by norm_num)).mpr
      (by nlinarith [q.hk₁])
    refine lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable h.1 ?_).mpr h)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact Real.rpow_nonneg hx.1.le _
  · have h := integrableOn_Ioi_rpow_of_lt (a := -(1 + q.k*q.p))
      (by linarith [mul_pos q.hk hp]) zero_lt_one
    refine lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable h.1 ?_).mpr h)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Real.rpow_nonneg (zero_lt_one.trans hx).le _

private lemma scaled (q : Params) {d : ℝ} (hd : 0 < d) (s : ℝ) :
    (∫⁻ t, kernel q ((t-s)/d)) = ENNReal.ofReal d * ∫⁻ x, kernel q x := by
  simp only [div_eq_mul_inv]
  rw [lintegral_sub_right_eq_self (fun t => kernel q (t*d⁻¹)) s,
    ← lintegral_map (km q) (measurable_mul_const d⁻¹),
    Real.map_volume_mul_right (inv_ne_zero hd.ne'), inv_inv, abs_of_pos hd,
    lintegral_smul_measure]
  rfl

private lemma major (q : Params) {d K s t z : ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (hs : 0 < s) (hsd : s < d) (hst : s < t)
    (hz : 0 ≤ z) (h₁ : z ≤ K * ((t-s)/d)) (h₂ : z ≤ K) :
    ENNReal.ofReal s ^ a q * (ENNReal.ofReal z ^ q.p /
      ENNReal.ofReal (t-s) ^ (1 + q.k*q.p)) ≤
    ENNReal.ofReal (d ^ a q * K ^ q.p / d ^ (1 + q.k*q.p)) *
      kernel q ((t-s)/d) := by
  have hp : 0 < q.p := lt_trans zero_lt_one q.hp
  have ha : 0 ≤ a q := mul_nonneg hp.le (sub_nonneg.mpr q.hμ₁)
  have hu := sub_pos.mpr hst
  let r := 1 + q.k*q.p
  have hr : 0 < r := add_pos zero_lt_one (mul_pos q.hk hp)
  let x := (t-s)/d
  have hx : 0 < x := div_pos hu hd
  have he : (t-s)^r = d^r*x^r := by
    rw [← Real.mul_rpow hd.le hx.le, mul_div_cancel₀ _ hd.ne']
  rw [ENNReal.ofReal_rpow_of_nonneg hs.le ha, ENNReal.ofReal_rpow_of_nonneg hz hp.le,
    ENNReal.ofReal_rpow_of_nonneg hu.le hr.le,
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hu r),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
  have hw := Real.rpow_le_rpow hs.le hsd.le ha
  unfold kernel
  by_cases h : x < 2
  · refine le_trans ?_ (mul_le_mul_right (le_add_right le_rfl) _)
    rw [indicator_of_mem (show x ∈ Ioo (0:ℝ) 2 from ⟨hx,h⟩),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [he, Real.rpow_sub hx]
    refine le_trans (mul_le_mul hw (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hz h₁ hp.le) (by positivity)) (by positivity) (by positivity)) ?_
    rw [Real.mul_rpow hK hx.le]
    exact le_of_eq (by ring)
  · refine le_trans ?_ (mul_le_mul_right (le_add_left le_rfl) _)
    rw [indicator_of_mem (show x ∈ Ioi (1:ℝ) from show 1 < x by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [he, Real.rpow_neg hx.le]
    refine le_trans (mul_le_mul hw (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hz h₂ hp.le) (by positivity)) (by positivity) (by positivity)) ?_
    exact le_of_eq (by ring)

universe u
variable {E : Type u} [NormedAddCommGroup E]

private lemma semiBound (q : Params) {d K : ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (v : ℝ → E) (hv : ∀ t, d ≤ t → v t = 0)
    (hl : ∀ t s, s < t → ‖v t - v s‖ ≤ K * ((t-s)/d))
    (hb : ∀ t s, ‖v t - v s‖ ≤ K) :
    semiPower q v ≤ ENNReal.ofReal ((K ^ q.p * (∫⁻ x, kernel q x).toReal) *
      d ^ (1 + a q - q.k*q.p)) := by
  let A := d ^ a q * K ^ q.p / d ^ (1 + q.k*q.p)
  have hA : 0 ≤ A := by unfold A; positivity
  let F := fun t s : ℝ => ENNReal.ofReal A * kernel q ((t-s)/d)
  have hm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F
    exact measurable_const.mul ((km q).comp (by fun_prop))
  have hp := zero_lt_one.trans q.hp
  calc
    semiPower q v ≤ ∫⁻ t, ∫⁻ s in Ioo 0 d, F t s := by
      refine le_trans ?_ (setLIntegral_le_lintegral (Ioo 0 q.b) _)
      apply lintegral_mono
      intro t
      dsimp only
      rw [← lintegral_indicator measurableSet_Ioo (F t)]
      refine le_trans ?_ (setLIntegral_le_lintegral (Ioo 0 t) _)
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      by_cases h : s < d
      · rw [indicator_of_mem (show s ∈ Ioo 0 d from ⟨hs.1,h⟩), ← ofReal_norm]
        exact major q hd hK hs.1 h hs.2 (norm_nonneg _) (hl t s hs.2) (hb t s)
      · rw [hv s (le_of_not_gt h), hv t ((le_of_not_gt h).trans hs.2.le)]
        simp [ENNReal.zero_rpow_of_pos hp]
    _ = ENNReal.ofReal A * (ENNReal.ofReal d * (∫⁻ x, kernel q x)) * ENNReal.ofReal d := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
      unfold F
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, scaled q hd]
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      simp only [mul_assoc]
    _ = _ := by
      rw [← ENNReal.ofReal_toReal (kfin q).ne,
        ← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul hA,
        ← ENNReal.ofReal_mul (by positivity)]
      simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      congr 1
      unfold A
      rw [Real.rpow_sub hd, Real.rpow_add hd, Real.rpow_add hd, Real.rpow_one]
      field_simp

private lemma lpBound (q : Params) {d : ℝ} (hd : 0 < d)
    (v : ℝ → E) (hv : ∀ t, d ≤ t → v t = 0) (hb : ∀ t, ‖v t‖ ≤ 1) :
    lpPower q v ≤ ENNReal.ofReal (1 * d ^ (1 + a q)) := by
  have hp := zero_lt_one.trans q.hp
  have ha : 0 ≤ a q := mul_nonneg hp.le (sub_nonneg.mpr q.hμ₁)
  calc
    lpPower q v ≤ ∫⁻ t : ℝ, (Ioo 0 d).indicator (fun _ => ENNReal.ofReal (d ^ a q)) t := by
      refine le_trans ?_ (setLIntegral_le_lintegral (Ioo 0 q.b) _)
      apply setLIntegral_mono' measurableSet_Ioo
      intro t ht
      by_cases h : t < d
      · rw [indicator_of_mem (show t ∈ Ioo 0 d from ⟨ht.1,h⟩),
          ENNReal.ofReal_rpow_of_nonneg ht.1.le ha, ← ofReal_norm]
        have he := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hb t)) hp.le
        rw [ENNReal.ofReal_one, ENNReal.one_rpow] at he
        exact (mul_le_of_le_one_right' he).trans
          (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.1.le h.le ha))
      · simp [hv t (le_of_not_gt h), ENNReal.zero_rpow_of_pos hp]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
        sub_zero, ← ENNReal.ofReal_mul (by positivity), one_mul, Real.rpow_add hd,
        Real.rpow_one, mul_comm]

private lemma rootBound {P : ℝ≥0∞} {B d r p : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hB : 0 ≤ B) (h : P ≤ ENNReal.ofReal (B * d ^ r)) :
    P < ⊤ ∧ (P ^ (1/p)).toReal ≤ B ^ (1/p) * d ^ (r/p) := by
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  rw [← ENNReal.toReal_rpow]
  refine (Real.rpow_le_rpow ENNReal.toReal_nonneg ht (by positivity : 0 ≤ 1/p)).trans_eq ?_
  rw [Real.mul_rpow hB (by positivity), ← Real.rpow_mul hd.le, mul_one_div]

/-- Test functions for the subcritical trace, with a common bound at every scale. -/
theorem shrinkingCutoff (q : Params) (_hk : q.k < theta q)
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (e : X) (he : ‖e‖ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < q.b →
      ∃ v : ℝ → X, ContDiff ℝ ∞ v ∧ v 0 = e ∧ (∀ t, δ ≤ t → v t = 0) ∧
        Mem q v ∧ lpNorm q v ≤ C * δ ^ theta q ∧
        seminorm q v ≤ C * δ ^ (theta q - q.k) := by
  let f : ContDiffBump (0 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport f.hasCompactSupport hf (by simp)
  let K : ℝ := max L 2
  have hK : 0 ≤ K := le_trans (by norm_num : (0:ℝ) ≤ 2) (le_max_right _ _)
  let B := K ^ q.p * (∫⁻ x, kernel q x).toReal
  have hB : 0 ≤ B := by unfold B; positivity
  let C := max 1 (B ^ (1/q.p))
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro d hd _
  let v : ℝ → X := fun t => f (t/d) • e
  have hv : ContDiff ℝ ∞ v :=
    (hf.comp (contDiff_id.div_const d)).smul contDiff_const
  have hz : ∀ t, d ≤ t → v t = 0 := by
    intro t ht
    have h : f.rOut ≤ dist (t/d) 0 := by
      rw [Real.dist_eq, sub_zero]
      exact le_trans (show f.rOut ≤ 1 by norm_num [f])
        (((one_le_div hd).mpr ht).trans (le_abs_self _))
    simp [v, f.zero_of_le_dist h]
  have hb : ∀ t, ‖v t‖ ≤ 1 := by
    intro t
    unfold v
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg f.nonneg]
    exact f.le_one
  have hl : ∀ t s, s < t → ‖v t - v s‖ ≤ K * ((t-s)/d) := by
    intro t s h
    unfold v
    rw [← sub_smul, norm_smul, he, mul_one, ← dist_eq_norm]
    refine (hL.dist_le_mul _ _).trans ?_
    rw [Real.dist_eq, ← sub_div, abs_of_pos (div_pos (sub_pos.mpr h) hd)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (div_pos (sub_pos.mpr h) hd).le
  have h₂ : ∀ t s, ‖v t - v s‖ ≤ K := by
    intro t s
    exact (norm_sub_le _ _).trans ((add_le_add (hb t) (hb s)).trans
      (by norm_num; exact le_max_right _ _))
  have hp := zero_lt_one.trans q.hp
  obtain ⟨h₁, h₁'⟩ := rootBound hd hp zero_le_one (lpBound q hd v hz hb)
  obtain ⟨h₃, h₃'⟩ := rootBound hd hp hB (semiBound q hd hK v hz hl h₂)
  refine ⟨v, hv, ?_, hz, ⟨hv.continuous.aestronglyMeasurable, h₁, h₃⟩, ?_, ?_⟩
  · have h : f 0 = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
    simp [v,h]
  · rw [Real.one_rpow] at h₁'
    exact h₁'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [sub_div, mul_div_cancel_right₀ _ hp.ne'] at h₃'
    exact h₃'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end FourVolumes.EQ01.Weighted
