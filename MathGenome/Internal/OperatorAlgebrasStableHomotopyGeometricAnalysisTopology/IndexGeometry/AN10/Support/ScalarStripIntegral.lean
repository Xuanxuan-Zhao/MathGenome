import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.ScalarStripIntegral
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.StripIntegral
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositivePowers
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.ScalarSpectralMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.LinearMap

noncomputable section
open Complex MeasureTheory ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
namespace IndexGeometry.AN10.ScalarStripIntegral
open PositivePowers FormEquation.Spec StripIntegral
universe u

lemma weight_pos (θ t : ℝ) : 0 < weight θ t :=
  div_pos (Real.exp_pos _) (mul_pos (by norm_num) (Real.cosh_pos _))

lemma weight_cont (θ : ℝ) : Continuous (weight θ) := by
  unfold weight
  exact Continuous.div (by fun_prop) (by fun_prop) fun t =>
    mul_ne_zero two_ne_zero (Real.cosh_pos _).ne'

lemma weight_int {θ : ℝ} (hθ : |θ| < Real.pi) : Integrable (weight θ) := by
  apply (decay_integrable (sub_pos.mpr hθ)).mono' (weight_cont θ).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_pos (weight_pos θ t)]
  unfold weight
  rw [Real.cosh_eq, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  calc
    _ ≤ Real.exp (|θ| * |t|) / Real.exp (Real.pi * |t|) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · rw [Real.exp_le_exp, ← abs_mul, neg_mul]
        exact neg_le_abs _
      · rcases le_total 0 t with h|h
        · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (by positivity)
        · rw [abs_of_nonpos h, mul_neg]; exact le_add_of_nonneg_left (by positivity)
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring

lemma sym_norm (t d : ℝ) : ‖symbol (-(I*t)) d‖ = 1 := by
  simp [symbol, logSymbol, Complex.norm_exp]

lemma scalar_norm (θ d t : ℝ) : ‖scalarKernel θ d t‖ = weight θ t := by
  rw [scalarKernel, norm_mul, sym_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (weight_pos θ t)]

lemma scalar_int {θ : ℝ} (hθ : |θ| < Real.pi) (d : ℝ) :
    Integrable (scalarKernel θ d) := by
  have hc : Continuous (scalarKernel θ d) := by
    have := weight_cont θ
    unfold scalarKernel symbol
    fun_prop
  exact (weight_int hθ).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => (scalar_norm θ d t).le)

private def test (θ d : ℝ) (z : ℂ) :=
  exp (I * θ * z + logSymbol d * (1/2 - z))

private lemma edges (θ d : ℝ) (hd : 0 < d) :
    edge (test θ d) = fun t =>
      (2 * (d + exp (I * θ)) * exp (-I * θ / 2)) * scalarKernel θ d t := by
  funext t
  have h₁ : test θ d (1/2 + t*I) =
      exp (I * θ) * exp (-I * θ / 2) * Real.exp (-θ*t) * symbol (-(I*t)) d := by
    unfold test symbol
    rw [ofReal_exp, ← exp_add, ← exp_add, ← exp_add]
    push_cast
    congr 1
    ring_nf
    simp [I_sq, sub_eq_add_neg]
  have h₂ : test θ d (-(1/2) + t*I) =
      d * exp (-I * θ / 2) * Real.exp (-θ*t) * symbol (-(I*t)) d := by
    have he : (d : ℂ) = exp (logSymbol d) := by
      rw [logSymbol, ← ofReal_exp, Real.exp_log hd]
    unfold test symbol
    rw [he, ofReal_exp, ← exp_add, ← exp_add, ← exp_add]
    push_cast
    congr 1
    ring_nf
    simp [I_sq, sub_eq_add_neg]
  rw [edge_eq, h₁, h₂, smul_eq_mul, scalarKernel, weight]
  push_cast
  ring

private lemma test_bound (θ d x y : ℝ) (hx : x ∈ Set.Icc (-(1/2) : ℝ) (1/2)) :
    ‖test θ d (x + y * I)‖ ≤ Real.exp (|θ| * |y|) * Real.exp |Real.log d| := by
  rw [test, norm_exp, ← Real.exp_add, Real.exp_le_exp]
  simp [logSymbol]
  have h : -θ * y ≤ |θ| * |y| := by
    rw [← abs_mul, neg_mul]; exact neg_le_abs _
  have h' := mul_le_mul_of_nonneg_right (le_abs_self (Real.log d))
    (show 0 ≤ 1/2 - x by linarith [hx.2])
  nlinarith [hx.1, abs_nonneg (Real.log d)]

theorem scalar : Spec.scalar := by
  intro θ hθ
  refine ⟨weight_int hθ, ?_⟩
  intro d hd
  have hi := scalar_int hθ d
  refine ⟨hi, ?_⟩
  have hdif : Differentiable ℂ (test θ d) := by unfold test; fun_prop
  have h := strip_formula hdif (abs_nonneg θ) hθ (test_bound θ d)
    (by rw [edges θ d hd]; exact hi.const_mul _)
  have h0 : test θ d 0 = ↑(Real.sqrt d) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd, ofReal_exp]
    simp [test, logSymbol]
  rw [edges θ d hd, integral_const_mul, smul_eq_mul, h0] at h
  have he : (exp (-I * θ / 2) * ∫ t, scalarKernel θ d t) * (d + exp (I * θ)) =
      ↑(Real.sqrt d) := by linear_combination h / 2
  have hn : (d : ℂ) + exp (I * θ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne') he.symm
  exact (eq_div_iff hn).mpr he

open ExpandedFA.Semigroups.Stone
open ExpandedFA.SpectralMeasure.Spec
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)

lemma multiplier_bound {θ : ℝ} (hθ : |θ| < Real.pi) (d : ℝ) :
    ‖multiplier θ d‖ ≤ ∫ t, weight θ t := by
  by_cases hd : 0 < d
  · rw [← ((scalar θ hθ).2 d hd).2, norm_mul, norm_exp]
    simp only [div_ofNat_re, neg_mul, neg_re, mul_re, I_re, I_im, ofReal_im, zero_mul,
      one_mul, sub_zero, neg_zero, zero_div, Real.exp_zero, one_mul]
    exact norm_integral_le_of_norm_le (weight_int hθ)
      (Filter.Eventually.of_forall fun t => (scalar_norm θ d t).le)
  · simp only [multiplier, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hd), ofReal_zero,
      zero_div, norm_zero]
    exact integral_nonneg fun t => (weight_pos θ t).le

lemma multiplier_bm {θ : ℝ} (hθ : |θ| < Real.pi) : IsBoundedMeasurable (multiplier θ) := by
  refine ⟨?_, _, multiplier_bound hθ⟩
  unfold multiplier
  fun_prop

lemma sym_bm (t : ℝ) : IsBoundedMeasurable (symbol (-(I*t))) :=
  ⟨symbol_measurable _, 1, fun d => (sym_norm t d).le⟩

lemma vector_int {θ : ℝ} (hθ : |θ| < Real.pi) (x : H) :
    Integrable (vectorKernel C θ x) := by
  have hc : Continuous (fun t : ℝ => C.integral (symbol (-(I*t))) x) := by
    simpa only [Function.comp_def, ofReal_neg, mul_neg] using
      (show Continuous (fun t : ℝ => C.integral (symbol (I * ((-t : ℝ) : ℂ))) x) from
        (continuous_spectralOperator (C.map Real.log Real.measurable_log) x).comp
          continuous_neg)
  have hk : Continuous (vectorKernel C θ x) :=
    (continuous_ofReal.comp (weight_cont θ)).smul hc
  apply ((weight_int hθ).mul_const ‖x‖).mono' hk.aestronglyMeasurable
  filter_upwards with t
  rw [vectorKernel, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos θ t)]
  apply mul_le_mul_of_nonneg_left _ (weight_pos θ t).le
  have hb := C.bound _ 1 (sym_bm t) zero_le_one (fun d => (sym_norm t d).le)
  simpa using (C.integral _).le_of_opNorm_le hb x

private lemma moment_re {f : ℝ → ℂ} (hf : IsBoundedMeasurable f) (x : H) :
    (∫ d, f d ∂C.measure x).re = (inner ℂ x (C.integral f x)).re := by
  have := C.finite x
  obtain ⟨M,_,hb⟩ := hf.nonneg_bound
  have hi : Integrable f (C.measure x) :=
    (integrable_const M).mono' hf.1.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  exact (integral_re hi).symm.trans (ScalarSpectralMoments.bounded_scalar_integral C f hf x)

lemma moment {f : ℝ → ℂ} (hf : IsBoundedMeasurable f) (x : H) :
    (∫ d, f d ∂C.measure x) = inner ℂ x (C.integral f x) := by
  apply Complex.ext (moment_re C hf x)
  have h := moment_re C (hf.smul I) x
  rw [C.smul I f hf, smul_apply, inner_smul_right] at h
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, I_mul_re, neg_inj] at h
  exact h

lemma diagonal {θ : ℝ} (hθ : |θ| < Real.pi) (hE : E (Set.Iic 0) = 0) (x : H) :
    inner ℂ x (C.integral (multiplier θ) x) =
      inner ℂ x (exp (-I * θ / 2) • ∫ t, vectorKernel C θ x t) := by
  have := C.finite x
  have hp : ∀ᵐ d ∂C.measure x, 0 < d := by
    rw [ae_iff]
    simp only [not_lt]
    exact (C.measure_apply x (Set.Iic 0) measurableSet_Iic).trans (by simp [hE])
  have hm : Measurable (Function.uncurry (fun t d => scalarKernel θ d t)) := by
    have hw := (weight_cont θ).measurable
    have hl := log_measurable
    unfold Function.uncurry scalarKernel symbol
    fun_prop
  have hi : Integrable (Function.uncurry (fun t d => scalarKernel θ d t))
      (volume.prod (C.measure x)) :=
    ((weight_int hθ).comp_fst (C.measure x)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (scalar_norm θ p.2 p.1).le)
  rw [← moment C (multiplier_bm hθ), inner_smul_right]
  calc
    _ = ∫ d, exp (-I * θ / 2) * (∫ t, scalarKernel θ d t) ∂C.measure x := by
      apply integral_congr_ae
      filter_upwards [hp] with d hd
      exact ((scalar θ hθ).2 d hd).2.symm
    _ = _ := by
      rw [integral_const_mul, ← integral_integral_swap hi]
      congr 1
      rw [← innerSL_apply_apply, ← (innerSL ℂ x).integral_comp_comm (vector_int C hθ x)]
      apply integral_congr_ae
      filter_upwards with t
      simp only [scalarKernel, integral_const_mul, moment C (sym_bm t), innerSL_apply_apply,
        vectorKernel, inner_smul_right]

theorem vector : Spec.vector.{u} := by
  intro H _ _ _ E D C θ h
  obtain ⟨_,hp,hi,hD,hθ⟩ := h
  subst D
  have hE := nonpositive_null C hp hi
  refine ⟨multiplier_bm hθ, C.bound _ _ (multiplier_bm hθ)
    (integral_nonneg fun t => (weight_pos θ t).le) (multiplier_bound hθ), ?_⟩
  let T : H →ₗ[ℂ] H :=
    { toFun := fun x => exp (-I * θ / 2) • ∫ t, vectorKernel C θ x t
      map_add' := by
        intro x y
        have he : vectorKernel C θ (x+y) = fun t =>
            vectorKernel C θ x t + vectorKernel C θ y t := by
          funext t
          simp [vectorKernel, smul_add]
        rw [he, integral_add (vector_int C hθ x) (vector_int C hθ y), smul_add]
      map_smul' := by
        intro a x
        have he : vectorKernel C θ (a • x) = fun t => a • vectorKernel C θ x t := by
          funext t
          rw [vectorKernel, vectorKernel, map_smul, smul_comm]
        rw [he, integral_smul, RingHom.id_apply, smul_comm] }
  have he : (C.integral (multiplier θ)).toLinearMap = T := by
    apply (ext_inner_map _ _).mp
    intro x
    rw [← inner_conj_symm, ← inner_conj_symm (T x) x]
    exact congrArg (starRingEnd ℂ) (diagonal C hθ hE x)
  exact fun x => ⟨vector_int C hθ x, DFunLike.congr_fun he x⟩

end IndexGeometry.AN10.ScalarStripIntegral
