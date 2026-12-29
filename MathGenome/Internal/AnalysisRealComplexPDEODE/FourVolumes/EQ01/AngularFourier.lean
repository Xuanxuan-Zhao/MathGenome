import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.AngularFourier

noncomputable section
open Real MeasureTheory SchwartzMap
open scoped FourierTransform
namespace FourVolumes.EQ01.AngularFourier
open FourVolumes.EQ01.Spatial.Spec

abbrev transform : Spec.transformType := @Spec.transform

theorem rescale : Spec.rescaleType := by
  intro n u η
  unfold Spec.transform
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_right, smul_eq_mul]
  push_cast
  ring_nf

theorem inversion : Spec.inversionType := by
  intro n u x
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun ξ : Space n => Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I) * Spec.transform u ξ)
    (2 * π) (hR := by positivity)
  have hd : Module.finrank ℝ (Space n) = n := by simp [Space, P201.Space, P201Specs.Space]
  rw [hd] at h
  rw [← h, ← congrFun (u.continuous.fourierInv_fourier_eq u.integrable (𝓕 u).integrable) x,
    Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with η
  rw [rescale, real_inner_smul_right, real_inner_comm x, smul_eq_mul]

open LineDeriv

private theorem at_frequency {n : ℕ} (u : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    Spec.transform u ξ = 𝓕 u ((2 * π)⁻¹ • ξ) := by
  have h := rescale u ((2 * π)⁻¹ • ξ)
  rw [smul_inv_smul₀ (by positivity : 2 * π ≠ 0)] at h
  exact h

theorem derivative : Spec.derivativeType := by
  intro n u v ξ
  obtain ⟨η, rfl⟩ : ∃ η : Space n, (2 * π) • η = ξ :=
    ⟨_, smul_inv_smul₀ (by positivity : 2 * π ≠ 0) ξ⟩
  have hg : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [rescale, rescale]
  change 𝓕 (∂_{v} u) η = _ * 𝓕 u η
  rw [fourier_lineDerivOp_eq, smul_apply]
  simp only [smulLeftCLM_apply hg,
    Complex.real_smul, smul_eq_mul, real_inner_smul_left]
  push_cast
  ring

theorem multiplication : Spec.multiplicationType := by
  intro n u v ξ
  have hg : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  let w := smulLeftCLM ℂ (inner ℝ · v) u
  have hw : ⇑w = fun x => (inner ℝ x v : ℂ) * u x := by
    simp only [w, smulLeftCLM_apply hg, Complex.real_smul]
  rw [← hw, at_frequency]
  let L := (2 * π)⁻¹ • ContinuousLinearMap.id ℝ (Space n)
  have he : Spec.transform u = ⇑(𝓕 u : SchwartzMap (Space n) ℂ) ∘ L := funext (at_frequency u)
  rw [he, (SchwartzMap.hasFDerivAt (𝓕 u) (L ξ) |>.comp ξ L.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  change 𝓕 w (L ξ) = Complex.I * fderiv ℝ ⇑(𝓕 u : SchwartzMap (Space n) ℂ) (L ξ) ((2 * π)⁻¹ • v)
  rw [map_smul, ← lineDerivOp_apply_eq_fderiv, lineDerivOp_fourier_eq,
    FourierTransform.fourier_smul, Complex.real_smul]
  change 𝓕 w (L ξ) = Complex.I * (↑((2 * π)⁻¹ : ℝ) *
    (-(2 * (π : ℂ) * Complex.I) * 𝓕 w (L ξ)))
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring_nf
  simp [Complex.I_sq]

end FourVolumes.EQ01.AngularFourier
