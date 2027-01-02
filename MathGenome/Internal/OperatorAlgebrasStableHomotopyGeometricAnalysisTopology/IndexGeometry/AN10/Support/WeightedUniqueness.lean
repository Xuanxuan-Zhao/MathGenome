import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.WeightedUniqueness
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform

namespace IndexGeometry.AN10

private lemma decay {s : ℝ} (hs : -1 < s) :
    Integrable (fun x : ℝ => |x| ^ s * exp (-1 * |x|)) := by
  have h : IntegrableOn (fun x : ℝ => |x| ^ s * exp (-1 * |x|)) (Ioi 0) := by
    have hi := integrableOn_rpow_mul_exp_neg_mul_rpow hs (show (0:ℝ) < 1 by norm_num)
      (show (0:ℝ) < 1 by norm_num)
    simp only [Real.rpow_one] at hi
    exact hi.congr_fun (fun x hx => by simp [abs_of_pos (show 0 < x from hx)]) measurableSet_Ioi
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, h⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, neg_preimage, neg_Iio, neg_zero] using h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma weight_bound {z : ℂ} (hz : |z.re| < 1) (t : ℝ) (v : H)
    {C : ℝ} (hv : ‖v‖ ≤ C) :
    ‖Complex.exp (z * t) • ((2 * cosh (π * t))⁻¹ • v)‖ ≤ exp (-1 * |t|) * C := by
  have hd : 0 < 2 * cosh (π * t) := mul_pos two_pos (cosh_pos _)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    ← mul_assoc, ← div_eq_mul_inv]
  refine mul_le_mul ?_ hv (norm_nonneg _) (exp_pos _).le
  have hl : exp (π * |t|) ≤ 2 * cosh (π * t) := by
    rw [← cosh_abs, abs_mul, abs_of_pos pi_pos, cosh_eq]
    linarith [exp_pos (-(π * |t|))]
  calc
    _ ≤ exp (z.re * t) / exp (π * |t|) :=
      div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) hl
    _ ≤ _ := by
      rw [← exp_sub, exp_le_exp]
      have h := le_trans (le_abs_self (z.re * t))
        ((abs_mul z.re t).le.trans (mul_le_mul_of_nonneg_right hz.le (abs_nonneg t)))
      nlinarith [mul_nonneg (sub_nonneg.mpr pi_gt_three.le) (abs_nonneg t), abs_nonneg t]

theorem weightedUniqueness (f : ℝ → H) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C)
    (h : ∀ θ : ℝ, |θ| < π →
      (∫ t : ℝ, (Real.exp (-θ * t) / (2 * Real.cosh (π * t))) • f t) = 0)
    (t : ℝ) : f t = 0 := by
  obtain ⟨C, hC⟩ := hb
  let g := fun x : ℝ => (2 * cosh (π * x))⁻¹ • f x
  have hg : Continuous g := by
    have hd : ∀ x : ℝ, 2 * cosh (π * x) ≠ 0 :=
      fun x => (mul_pos two_pos (cosh_pos _)).ne'
    unfold g
    fun_prop (disch := exact hd _)
  let F := fun (z : ℂ) (x : ℝ) => Complex.exp (z * x) • g x
  let D := fun (z : ℂ) (x : ℝ) => (x : ℂ) • F z x
  let U := {z : ℂ | |z.re| < 1}
  have ho : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hu : IsPreconnected U := by
    have he : U = {z : ℂ | -1 < z.re} ∩ {z : ℂ | z.re < 1} := by
      ext z
      exact abs_lt (a := z.re) (b := (1 : ℝ))
    rw [he]
    exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
  have hc (z : ℂ) : Continuous (F z) := by unfold F; fun_prop
  have hi (z : ℂ) (hz : z ∈ U) : Integrable (F z) := by
    have hi₀ : Integrable (fun x : ℝ => exp (-1 * |x|) * C) := by
      simpa using (decay (s := 0) (by norm_num)).mul_const C
    exact hi₀.mono' (hc z).aestronglyMeasurable
      (ae_of_all _ fun x => weight_bound hz x _ (hC x))
  let L := fun z : ℂ => ∫ x, F z x
  have ha : AnalyticOnNhd ℂ L U := by
    refine DifferentiableOn.analyticOnNhd ?_ ho
    intro z hz
    have hid : Integrable (fun x : ℝ => |x| * (exp (-1 * |x|) * C)) := by
      simpa [mul_assoc] using (decay (s := 1) (by norm_num)).mul_const C
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
      (ho.mem_nhds hz) (Eventually.of_forall fun w => (hc w).aestronglyMeasurable)
      (hi z hz) ?_ ?_ hid ?_).2.differentiableAt.differentiableWithinAt
    · exact (show Continuous (D z) by unfold D; fun_prop).aestronglyMeasurable
    · refine ae_of_all _ fun x w hw => ?_
      simp only [D, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (weight_bound hw x _ (hC x)) (abs_nonneg _)
    · refine ae_of_all _ fun x w _ => ?_
      simpa [F, D, smul_smul, mul_comm] using
        (((hasDerivAt_id' w).mul_const (x : ℂ)).cexp.smul_const (g x))
  have hz : (0 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), L z = 0 := by
    have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      rw [← Complex.ofReal_zero]
      exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (fun x hx => by simpa using hx)
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (isOpen_lt continuous_abs continuous_const |>.mem_nhds
        (show (0 : ℝ) ∈ {x : ℝ | |x| < π} by simpa using pi_pos))] with r hr
    have hr' : |r| < π := hr
    simpa only [L, F, g, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.coe_smul,
      smul_smul, neg_neg, div_eq_mul_inv] using h (-r) (by rwa [abs_neg])
  have hL := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero hu hz hfreq
  have hfour : 𝓕 g = 0 := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    let z : ℂ := ↑(-2 * π * w) * Complex.I
    have hw : z ∈ U := by simp [z, U]
    refine Eq.trans ?_ (hL hw)
    unfold L F
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    congr 1
    congr 1
    unfold z
    push_cast
    ring_nf
  have hig : Integrable g := by simpa [F] using hi 0 hz
  have hinv := hg.fourierInv_fourier_eq hig (by rw [hfour]; exact integrable_zero _ _ _)
  rw [hfour] at hinv
  have he : (2 * cosh (π * t))⁻¹ • f t = 0 := by
    change g t = 0
    rw [← hinv, Real.fourierInv_eq]
    simp
  exact (smul_eq_zero.mp he).resolve_left (inv_ne_zero (mul_pos two_pos (cosh_pos _)).ne')

end IndexGeometry.AN10
