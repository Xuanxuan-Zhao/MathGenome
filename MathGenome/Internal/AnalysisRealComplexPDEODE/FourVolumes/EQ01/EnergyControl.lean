import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.EnergyControl
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C05_06

namespace FourVolumes.EQ01.EnergyControl
open MeasureTheory Triple.Spec Forms.Spec Set

private lemma sqIntegral {μ : Measure ℝ} {E : Type*} [NormedAddCommGroup E]
    (x : Lp E 2 μ) : (∫ t, ‖x t‖ ^ 2 ∂μ) = ‖x‖ ^ 2 := by
  let y := (Lp.memLp x).norm.toLp _
  have hy : ‖y‖ = ‖x‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
    exact Lp.aestronglyMeasurable x
  rw [← hy, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(Lp.memLp x).norm.coeFn_toLp] with t h
  change y t = ‖x t‖ at h
  simp [h, sq]

private lemma derivativeBound {μ : Measure ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : Lp E 2 μ) (d f : Lp F 2 μ) (M : ℝ)
    (h : ∀ᵐ t ∂μ, ‖d t‖ ≤ ‖f t‖ + M * ‖x t‖) :
    ‖d‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 + (2 * M ^ 2) * ‖x‖ ^ 2 := by
  have hf := (Lp.memLp f).norm.integrable_sq.const_mul (2 : ℝ)
  have hx := (Lp.memLp x).norm.integrable_sq.const_mul (2 * M ^ 2)
  rw [← sqIntegral d, ← sqIntegral f, ← sqIntegral x, ← integral_const_mul,
    ← integral_const_mul, ← integral_add hf hx]
  apply integral_mono_ae (Lp.memLp d).norm.integrable_sq (hf.add hx)
  filter_upwards [h] with t ht
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  simp only [Pi.add_apply]
  nlinarith only [sq_nonneg (‖f t‖ - M * ‖x t‖)]

private lemma youngStep {α ω X U F D A : ℝ} (ha : 0 < α)
    (hc : α * X ^ 2 ≤ A + ω * U ^ 2) (he : D + A ≤ F * X) :
    2 * D + α * X ^ 2 ≤ 2 * |ω| * U ^ 2 + α⁻¹ * F ^ 2 := by
  have hy : 2 * F * X ≤ α * X ^ 2 + α⁻¹ * F ^ 2 := by
    field_simp
    nlinarith only [sq_nonneg (α * X - F)]
  linarith only [hc, he, hy, mul_le_mul_of_nonneg_right (le_abs_self ω) (sq_nonneg U)]

private lemma combine {M α L G F S X D E : ℝ} (ha : 0 < α) (hl : 0 ≤ L)
    (hg : E ≤ G) (gn : 0 ≤ G) (fn : 0 ≤ F)
    (hs : S ≤ L * (E + α⁻¹ * F)) (hx : α * X ≤ L * (E + α⁻¹ * F))
    (hd : D ≤ 2 * F + 2 * M ^ 2 * X) :
    S + X + D ≤ (L * (1 + α⁻¹) * (1 + (1 + 2 * M ^ 2) * α⁻¹) + 2) * (G + F) := by
  have h : L * (E + α⁻¹ * F) ≤ L * (1 + α⁻¹) * (G + F) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hl
    linarith only [hg, fn, mul_nonneg (inv_nonneg.mpr ha.le) gn]
  have hX := (le_inv_mul_iff₀ ha).mpr (hx.trans h)
  linarith only [hs.trans h, hd, gn, mul_le_mul_of_nonneg_left hX
    (show 0 ≤ 1 + 2 * M ^ 2 by positivity)]

universe a b c
set_option maxHeartbeats 800000 in
theorem estimate : statement.{a,b,c} := by
  intro M α ω T ha
  let k := 2 * |ω|
  let L := Real.exp (∫ _t in Ioc 0 T.val, |k|)
  have hl : 0 < L := Real.exp_pos _
  refine ⟨L * (1 + α⁻¹) * (1 + (1 + 2 * M ^ 2) * α⁻¹) + 2, by positivity, ?_⟩
  intro 𝕜 V H _ _ _ _ _ _ _ i A _ hc f g p u hu h0 he hd
  let x := p.val.ofLp.1
  let E := fun t => ‖u t‖ ^ 2
  have prod := (C06_03.energyProduct.2 i T).2 p p u u hu hu
  have ac : AbsolutelyContinuousOnInterval E 0 T.val := by
    have h := (RCLike.reCLM (K := 𝕜)).lipschitz.comp_absolutelyContinuousOnInterval prod.1
    change AbsolutelyContinuousOnInterval (fun t => RCLike.re (inner 𝕜 (u t) (u t))) 0 T.val at h
    simpa only [inner_self_eq_norm_sq] using h
  have hm : Time.timeMeasure T = volume.restrict (Ioc 0 T.val) :=
    restrict_Ioo_eq_restrict_Ioc
  have hD : IntegrableOn (fun t => α * ‖x t‖ ^ 2) (Ioc 0 T.val) := by
    rw [IntegrableOn, ← hm]
    exact (Lp.memLp x).norm.integrable_sq.const_mul _
  have hb : IntegrableOn (fun t => α⁻¹ * ‖f t‖ ^ 2) (Ioc 0 T.val) := by
    rw [IntegrableOn, ← hm]
    exact (Lp.memLp f).norm.integrable_sq.const_mul _
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioc 0 T.val),
      0 ≤ α * ‖x t‖ ^ 2 ∧ 0 ≤ k ∧ 0 ≤ α⁻¹ * ‖f t‖ ^ 2 ∧
      deriv E t + α * ‖x t‖ ^ 2 ≤ k * E t + α⁻¹ * ‖f t‖ ^ 2 := by
    rw [← hm]
    filter_upwards [prod.2.2, hc.2, he, hu.2] with t ht htA htE htu
    have co := htA (x t)
    change u t = i.val (x t) at htu
    rw [← htu] at co
    have eq := congrArg RCLike.re htE
    rw [map_add] at eq
    refine ⟨by positivity, by unfold k; positivity, by positivity, ?_⟩
    unfold E
    rw [ht.deriv]
    exact youngStep ha co (eq.le.trans ((RCLike.re_le_norm _).trans ((f t).le_opNorm _)))
  have h := gronwallDissipation T.val T.property E _ (fun _ => k) _ ac
    (fun _ _ => sq_nonneg _) hD (integrableOn_const measure_Ioc_lt_top.ne) hb hdiff
  have hb' : (∫ t in Ioc 0 T.val, |α⁻¹ * ‖f t‖ ^ 2|) = α⁻¹ * ‖f‖ ^ 2 := by
    simp only [abs_mul, abs_inv, abs_of_pos ha, abs_pow, abs_norm]
    rw [← hm, integral_const_mul, sqIntegral]
  have hD' : (∫ t in Ioc 0 T.val, α * ‖x t‖ ^ 2) = α * ‖x‖ ^ 2 := by
    rw [← hm, integral_const_mul, sqIntegral]
  have hs := h.2.1
  have hx := h.2.2.1
  rw [hb'] at hs
  rw [hb', hD'] at hx
  exact combine ha hl.le (pow_le_pow_left₀ (norm_nonneg _) h0 2)
    (sq_nonneg _) (sq_nonneg _) hs hx (derivativeBound x _ f M hd)

end FourVolumes.EQ01.EnergyControl
