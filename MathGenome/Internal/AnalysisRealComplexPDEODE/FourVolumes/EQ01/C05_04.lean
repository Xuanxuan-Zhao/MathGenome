import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C05_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GradientNorm
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C07_01
import MathGenome.Internal.LinearPDE.P201.Elliptic.NonsymmetricResolvent

noncomputable section
namespace FourVolumes.EQ01.C05_04
open P201Specs P201Specs.Nonsymmetric MeasureTheory P201.Elliptic.Nonsymmetric
open scoped ComplexConjugate ENNReal InnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

theorem sine : Spec.Sine := by
  refine ⟨Real.sin_zero, Real.sin_pi, ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩,
    by simp⟩, fun x => ⟨Real.hasDerivAt_sin x, Real.hasDerivAt_cos x, ?_⟩⟩
  simp [Real.deriv_sin, Real.deriv_cos]

private lemma vec_mem (Ω : Domain n) (b : Space n → Fin n → ℂ)
    (hb : MemLp b ∞ (domainMeasure Ω)) :
    MemLp (fun x => WithLp.toLp 2 (b x)) ∞ (domainMeasure Ω) :=
  (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearMap.comp_memLp' hb

private lemma mixed (b g : Fin n → ℂ) (z : ℂ) (f : Fin n → ℂ)
    (hf : ∀ i, ‖f i‖ = ‖b i‖ * ‖g i‖ * ‖z‖) :
    ‖∑ i, f i‖ ≤ ‖WithLp.toLp 2 b‖ * ‖WithLp.toLp 2 g‖ * ‖z‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [hf, ← Finset.sum_mul, PiLp.norm_eq_of_L2]
  exact mul_le_mul_of_nonneg_right
    (Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => ‖b i‖) (fun i => ‖g i‖)) (norm_nonneg _)

private lemma pointwise (b d g : Fin n → ℂ) (c z : ℂ) (B D C l : ℝ) (hl : 0 < l)
    (hb : ‖WithLp.toLp 2 b‖ ≤ B) (hd : ‖WithLp.toLp 2 d‖ ≤ D) (hc : ‖c‖ ≤ C) :
    -(l / 2) * ‖WithLp.toLp 2 g‖ ^ 2 - (C + (B+D)^2 / (2*l)) * ‖z‖ ^ 2 ≤
      RCLike.re ((∑ i, b i * g i * conj z) + (∑ i, d i * z * conj (g i)) + c*z*conj z) := by
  have h₁ := mixed b g z (fun i => b i * g i * conj z) (by simp)
  have h₂ := mixed d g z (fun i => d i * z * conj (g i)) (by simp [mul_right_comm])
  have h₃ := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖z‖)
  have hy := (garding_young_bound l (B+D) C ‖WithLp.toLp 2 g‖ ‖z‖ hl
    ((norm_nonneg _).trans hc)).2
  refine le_trans ?_ (abs_le.mp (RCLike.abs_re_le_norm _)).1
  rw [le_neg]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
    (norm_nonneg (WithLp.toLp 2 g))) (norm_nonneg z)
  have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
    (norm_nonneg (WithLp.toLp 2 g))) (norm_nonneg z)
  linarith

private lemma square {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Ω : Domain n} (u : MeasureTheory.Lp E 2 (domainMeasure Ω)) :
    Integrable (fun x => ‖u x‖ ^ 2) (domainMeasure Ω) ∧
    (∫ x, ‖u x‖ ^ 2 ∂domainMeasure Ω) = ‖u‖ ^ 2 := by
  constructor
  · have h := (L2.integrable_inner (𝕜 := ℂ) u u).re
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow] using h
  · rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner u u)]
    simp only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]

private lemma lower (Ω : Domain n) (q : Coefficients n ℂ) (hq : Bounded Ω q)
    (l : ℝ) (hl : 0 < l) (u : H10 ℂ Ω) :
    -(l / 2) * ‖hGradient u.val‖ ^ 2 - Spec.shift Ω q l * ‖hZeroUnderlying Ω u‖ ^ 2 ≤
      RCLike.re (lowerForm Ω q hq u u) := by
  have hi := ((lower_b_integrable Ω q hq u u).add (lower_d_integrable Ω q hq u u)).add
    (lower_c_integrable Ω q hq u u)
  simp only [Pi.add_def] at hi
  obtain ⟨hg, eg⟩ := square (Ω := Ω) (hGradient u.val)
  obtain ⟨hu, eu⟩ := square (Ω := Ω) (hZeroUnderlying Ω u)
  rw [lower_apply, ← integral_re hi, ← eg, ← eu, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hg.const_mul _) (hu.const_mul _)]
  apply integral_mono_ae ((hg.const_mul _).sub (hu.const_mul _)) hi.re
  filter_upwards [ae_le_lpNorm_exponent_top (vec_mem Ω _ hq.2.1),
    ae_le_lpNorm_exponent_top (vec_mem Ω _ hq.2.2.1), ae_le_lpNorm_exponent_top hq.2.2.2,
    show (hGradient u.val : Space n → EuclideanSpace ℂ (Fin n)) =ᵐ[domainMeasure Ω]
      fun x => WithLp.toLp 2 (fun i => hFirstDerivative u.val i x) from MemLp.coeFn_toLp _]
    with x hb hd hc hx
  simp only [Pi.sub_apply, hx]
  exact pointwise _ _ (fun i => hFirstDerivative u.val i x) _ (hZeroUnderlying Ω u x)
    _ _ _ _ hl hb hd hc

theorem garding : Spec.Garding := by
  intro m hm Ω hΩ q hq l hl hell
  let ω := Spec.shift Ω q l
  let a : Forms.Spec.Form ℂ (H10 ℂ Ω) (H10 ℂ Ω) := boundedForm Ω q hq
  let j := hZeroUnderlying (𝕜 := ℂ) Ω
  let s := a + (ω : ℂ) • (innerSLFlip ℂ).bilinearComp j j
  obtain ⟨C, hC, hP⟩ := GradientNorm.poincare hm ℂ Ω hΩ
  let α := (l / 2) / C ^ 2
  have hα : 0 < α := by unfold α; positivity
  have hω : 0 ≤ ω := add_nonneg lpNorm_nonneg (by positivity)
  have hdiag (u : H10 ℂ Ω) : α * ‖u‖ ^ 2 ≤ (a u u).re + ω * ‖j u‖ ^ 2 := by
    have hp := principal_coercive Ω q hq l hell u
    have hb := lower Ω q hq l hl u
    have hscale : α * ‖u‖ ^ 2 ≤ (l / 2) * ‖hGradient u.val‖ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hP u).2 2)
        hα.le).trans ?_
      rw [mul_pow, ← mul_assoc, show α * C ^ 2 = l / 2 from div_mul_cancel₀ _ (by positivity)]
    change _ ≤ RCLike.re (principalForm Ω q hq u u + lowerForm Ω q hq u u) +
      Spec.shift Ω q l * ‖hZeroUnderlying Ω u‖ ^ 2
    rw [map_add]
    linarith
  refine ⟨hω, a, s, α, hα, boundedForm_apply Ω q hq, fun _ _ => rfl, hdiag, ?_⟩
  apply C07_01.lax_milgram ℂ (H10 ℂ Ω) s α hα
  intro u
  change _ ≤ (a u u + (ω : ℂ) * inner ℂ (j u) (j u)).re
  rw [inner_self_eq_norm_sq_to_K]
  simpa [← Complex.ofReal_pow] using hdiag u

end FourVolumes.EQ01.C05_04
