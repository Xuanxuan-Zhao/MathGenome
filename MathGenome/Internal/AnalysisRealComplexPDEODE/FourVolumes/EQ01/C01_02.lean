import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C01_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.AngularFourier
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Symbols
import Batteries.Tactic.OpenPrivate

noncomputable section
open Real MeasureTheory SchwartzMap
open scoped FourierTransform
namespace FourVolumes.EQ01.C01_02
open Spatial.Spec Symbols.Spec AngularFourier.Spec
open P201Specs.Operators (schwartzPartial)
open private fourier_schwartzPartial from MathGenome.Internal.LinearPDE.P201.Common.Operators

variable {n N M m : ℕ}

private def row (B : Index n m → Matrix (Fin M) (Fin N) ℂ)
    (u : Fin N → SchwartzMap (Space n) ℂ) (i : Fin M) : SchwartzMap (Space n) ℂ :=
  ∑ a, ∑ j, B a i j • schwartzPartial a.2.val (u j)

private theorem row_apply (B : Index n m → Matrix (Fin M) (Fin N) ℂ)
    (u : Fin N → SchwartzMap (Space n) ℂ) (i : Fin M) (y : Space n) :
    row B u i y = action (fun _ => B) (fun z j => u j z) y i := by
  simp only [row, sum_apply, smul_apply, smul_eq_mul, P201.Operators.schwartzPartialRealization,
    action, Finset.sum_apply, Matrix.mulVec, dotProduct, jet]

private theorem row_transform (A : Coefficients ℂ n N M m)
    (u : Fin N → SchwartzMap (Space n) ℂ) (i : Fin M) (x ξ : Space n) :
    transform (row (A x) u i) ξ =
      (fullSymbol A x ξ).mulVec (fun j => transform (u j) ξ) i := by
  obtain ⟨η, rfl⟩ : ∃ η : Space n, (2 * π) • η = ξ :=
    ⟨_, smul_inv_smul₀ (by positivity : 2 * π ≠ 0) ξ⟩
  have hr (v : SchwartzMap (Space n) ℂ) : transform v ((2 * π) • η) = 𝓕 v η := AngularFourier.rescale v η
  simp_rw [hr]
  change FourierTransform.fourierCLM ℂ (SchwartzMap (Space n) ℂ) (row (A x) u i) η = _
  simp only [row, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    FourierTransform.fourierCLM_apply, fourier_schwartzPartial, P201.Operators.symbolMonomialCounts,
    fullSymbol, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  have hc : ∀ z : ℂ, complexify z = z := fun z => Complex.re_add_im z
  rw [hc]
  unfold frequencyPower
  ring

theorem multiplier : Spec.multiplierType := by
  intro n N M m B u ξ i
  simp_rw [← row_apply]
  exact row_transform (fun _ => B) u i 0 ξ

theorem representation : Spec.representationType := by
  intro n N M m A u x i
  have h := AngularFourier.inversion (row (A x) u i) x
  simp_rw [row_transform A u i x] at h
  rw [row_apply] at h
  exact h

theorem dConvention : Spec.dConventionType := by
  intro n N M m A x ξ u
  dsimp only
  constructor
  · unfold action
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_inv_smul₀ (pow_ne_zero _ Complex.I_ne_zero)]
  · unfold fullSymbol
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc : (A x a).map complexify = A x a := by
      ext i j
      exact Complex.re_add_im _
    rw [hc, smul_smul]
    unfold frequencyPower
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _), mul_comm]

private theorem term (x : Space n) (p : Space n → ℂ)
    (u : SchwartzMap (Space n) ℂ) (hp : Continuous p)
    (hb : ∃ (C : ℝ) (k : ℕ), ∀ ξ, ‖p ξ‖ ≤ C * (1 + ‖ξ‖ ^ k)) :
    Integrable (fun ξ => Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I) *
      (p ξ * transform u ξ)) := by
  let L : Space n ≃L[ℝ] Space n :=
    (LinearEquiv.smulOfNeZero ℝ (Space n) (2 * π)⁻¹ (by positivity)).toContinuousLinearEquiv
  let v := compCLMOfContinuousLinearEquiv ℂ L (𝓕 u)
  have he : transform u = ⇑v := by
    funext ξ
    have h := AngularFourier.rescale u ((2 * π)⁻¹ • ξ)
    rw [smul_inv_smul₀ (by positivity : 2 * π ≠ 0)] at h
    exact h
  rw [he]
  obtain ⟨C,k,h⟩ := hb
  have hv := v.continuous
  apply ((v.integrable.norm.add (v.integrable_pow_mul volume k)).const_mul C).mono'
    (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards with ξ
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (mul_le_mul_of_nonneg_right (h ξ) (norm_nonneg (v ξ))).trans_eq (by simp only [Pi.add_apply]; ring)

theorem convergence : Spec.convergenceType := by
  intro n N x p u hp hb
  simp_rw [Finset.mul_sum]
  exact integrable_finsetSum _ fun j _ => term x (p j) (u j) (hp j) (hb j)

theorem sqrtExample : Spec.sqrtExampleType := by
  intro n x u
  simp_rw [mul_assoc]
  apply term x (fun ξ => (Real.sqrt (1 + ‖ξ‖ ^ 2) : ℂ)) u (by fun_prop)
  refine ⟨1, 1, fun ξ => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), one_mul, pow_one]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg ξ]⟩

end FourVolumes.EQ01.C01_02
