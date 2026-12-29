import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C04_CHRISTOFFEL_DARBOUX
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.KernelFormula
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Polynomial NumAnalysis206.Quadrature
namespace JointExpansions.AN13

private lemma diagIdentity {ν : Measure ℝ} {p : ℕ → ℝ[X]}
    (hf : KernelFormula ν p) (n : ℕ) (x : ℝ) (k : ℝ[X])
    (hk : ∀ y, k.eval y = cdKernel p n x y) :
    cdKernel p n x x = recurrenceBeta p (n + 1) *
      ((derivative (p (n+1))).eval x * (p n).eval x -
       (derivative (p n)).eval x * (p (n+1)).eval x) := by
  have e : (C x - X) * k = C (recurrenceBeta p (n+1)) *
      (C ((p (n+1)).eval x) * p n - C ((p n).eval x) * p (n+1)) := by
    apply Polynomial.funext
    intro y
    simp only [eval_mul, eval_sub, eval_C, eval_X, hk]
    exact hf.formula n x y
  have h := congrArg (fun a : ℝ[X] => (derivative a).eval x) e
  simp only [derivative_mul, derivative_sub, derivative_C, derivative_X,
    eval_add, eval_mul, eval_sub, eval_zero, eval_one, eval_C, eval_X, hk] at h
  linear_combination -h

private lemma diagPositive {ν : Measure ℝ} {p : ℕ → ℝ[X]}
    (hp : IsOrthogonalFamily ν p) (n : ℕ) (x : ℝ) : 0 < cdKernel p n x x := by
  have h := hp.positive 0
  have e := eq_C_of_degree_le_zero (p := p 0) (by simp [hp.degree_eq])
  have hx : 0 < (p 0).eval x := by
    rw [e, leadingCoeff_C] at h
    rw [e, eval_C]
    exact h
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨0, by simp, mul_pos hx hx⟩

private lemma compactIntegral {I : Set ℝ} (hI : IsCompact I)
    (μ : Measure I) [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (μ.map Subtype.val) := by
  let : CompactSpace I := isCompact_iff_compactSpace.mp hI
  exact (integrable_map_measure hf.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mpr
    ((hf.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

private lemma mapEval (r : ℝ[X]) (y : ℝ) :
    (r.map Complex.ofRealHom).eval (y : ℂ) = Complex.ofReal (r.eval y) :=
  eval_map_apply Complex.ofRealHom y

open private reproduceComplex from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.KernelFormula

theorem christoffelDarboux : christoffelDarbouxSpec := by
  intro I hI μ _ hs ν
  obtain ⟨hm, _, hex⟩ := orthogonalFamily I hI μ hs
  refine ⟨hex, ?_⟩
  intro p hp
  have hf : KernelFormula ν p := kernelFormula I hI μ hs p hp
  refine ⟨hp.positive, hf, ?_⟩
  intro n x D
  let k : ℝ[X] := ∑ j ∈ Finset.range (n+1), (p j).eval x • p j
  have hk (y : ℝ) : k.eval y = cdKernel p n x y := by
    simp only [k, eval_finsetSum, eval_smul, smul_eq_mul, cdKernel]
  have kd : k ∈ degreeLE ℝ n := by
    apply Submodule.sum_mem
    intro j hj
    apply Submodule.smul_mem
    rw [mem_degreeLE, hp.degree_eq, Nat.cast_le]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hd : 0 < D := diagPositive hp n x
  refine ⟨diagIdentity hf n x k hk, hd, ?_⟩
  let r := D⁻¹ • k
  have rd : r.degree ≤ n := mem_degreeLE.mp ((degreeLE ℝ n).smul_mem D⁻¹ kd)
  have hr (y : ℝ) : r.eval y = cdKernel p n x y / D := by
    rw [show r = D⁻¹ • k from rfl, eval_smul, smul_eq_mul, hk, div_eq_inv_mul]
  have rx : r.eval x = 1 := (hr x).trans (div_self hd.ne')
  have ri : (∫ y, (r.eval y)^2 ∂ν) = 1 / D := by
    have he (y : ℝ) : r.eval y ^ 2 = D⁻¹ * (cdKernel p n x y * r.eval y) := by
      rw [sq, ← mul_assoc, ← div_eq_inv_mul, ← hr]
    simp only [he, integral_const_mul, hf.reproduce n x r rd, rx, mul_one, one_div]
  have lb (q : ℂ[X]) (hq : q.degree ≤ n) (hx : q.eval (x : ℂ) = 1) :
      1 / D ≤ ∫ y, ‖q.eval (y : ℂ)‖ ^ 2 ∂ν := by
    let F := fun y : ℝ => (cdKernel p n x y : ℂ) * q.eval (y : ℂ)
    have hi : Integrable F ν := (reproduceComplex hm hp n x q hq).1
    have he : (∫ y, RCLike.re (F y) ∂ν) = 1 := by
      rw [integral_re hi, show (∫ y, F y ∂ν) = 1 from
        (hf.reproduce_complex n x q hq).trans hx]
      rfl
    have hq' : Integrable (fun y : ℝ => ‖q.eval (y : ℂ)‖ ^ 2) ν :=
      compactIntegral hI μ ((q.continuous.comp Complex.continuous_ofReal).norm.pow 2)
    have hr' : Integrable (fun y => (r.eval y)^2) ν :=
      compactIntegral hI μ (r.continuous.pow 2)
    have h := integral_mono (hi.re.const_mul (2 * D⁻¹)) (hq'.add hr') (by
      intro y
      change 2 * D⁻¹ * (F y).re ≤ ‖q.eval (y : ℂ)‖ ^ 2 + r.eval y ^ 2
      have ht : 2 * D⁻¹ * (F y).re = 2 * r.eval y * (q.eval (y : ℂ)).re := by
        simp only [F, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hr, div_eq_inv_mul]
        ring
      rw [ht]
      have hz := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (q.eval (y : ℂ))) 2
      rw [sq_abs] at hz
      nlinarith [sq_nonneg (r.eval y - (q.eval (y : ℂ)).re)])
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, he, integral_add hq' hr', ri] at h
    rw [one_div] at h ⊢
    linarith
  refine ⟨⟨r, rd, hr, rx, ?_, degree_map_le.trans rd, ?_, ?_⟩, ?_, lb⟩
  · simpa only [sq_abs] using ri
  · rw [mapEval, rx, Complex.ofReal_one]
  · simpa only [mapEval, Complex.norm_real, Real.norm_eq_abs, sq_abs] using ri
  · intro q hq hx
    have h := lb (q.map Complex.ofRealHom) (degree_map_le.trans hq)
      (by rw [mapEval, hx, Complex.ofReal_one])
    simpa only [mapEval, Complex.norm_real, Real.norm_eq_abs] using h

end JointExpansions.AN13
