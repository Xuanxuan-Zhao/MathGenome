import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.FourierSeries
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.RieszThorin
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.PeriodicHausdorffYoung
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Batteries.Tactic.OpenPrivate

/-! Hausdorff–Young for the Fourier coefficients of the probability torus. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open ExpandedFA.Interpolation.RieszThorinSpec (SumSpace EndpointBound Interpolates)
open scoped ENNReal ComplexConjugate

namespace AN06.Fourier

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩

open private mode_norm from MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.FejerKernel
open private mode_neg_eq_conj from MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.TorusBasis

private theorem integrable_mul_mode {d : ℕ} {f : Torus 1 d → ℂ}
    (hf : Integrable f (haar 1 d)) (k : Frequency d) :
    Integrable (fun x => f x * mode 1 d k x) (haar 1 d) :=
  hf.mul_bdd (mode 1 d k).continuous.aestronglyMeasurable (ae_of_all _ fun x => (mode_norm d k x).le)

private theorem coefficient_bound_one {d : ℕ} (f : Torus 1 d → ℂ)
    (hf : MemLp f 1 (haar 1 d)) :
    MemLp (coefficient 1 d f) ∞ count ∧
      eLpNorm (coefficient 1 d f) ∞ count ≤ eLpNorm f 1 (haar 1 d) := by
  have hmeas : AEStronglyMeasurable (coefficient 1 d f) count :=
    (measurable_of_countable _).aestronglyMeasurable
  have hbound : eLpNorm (coefficient 1 d f) ∞ count ≤ eLpNorm f 1 (haar 1 d) := by
    rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_count, eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
    refine iSup_le fun k => ?_
    change ‖∫ x, f x * mode 1 d (-k) x ∂haar 1 d‖ₑ ≤ _
    refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun x => ?_)
    rw [enorm_mul, ← ofReal_norm (mode 1 d (-k) x), mode_norm, ENNReal.ofReal_one, mul_one]
  exact ⟨hbound.trans_lt hf.eLpNorm_lt_top, hbound⟩

private theorem coefficient_bound_two {d : ℕ} (hd : 1 ≤ d) (f : Torus 1 d → ℂ)
    (hf : MemLp f 2 (haar 1 d)) :
    MemLp (coefficient 1 d f) 2 count ∧
      eLpNorm (coefficient 1 d f) 2 count = eLpNorm f 2 (haar 1 d) := by
  let F := hf.toLp f
  have hparse := ((fourierSeries.2 d hd).1.2.2.2.1 F).2
  change HasSum (fun k => ‖coefficient 1 d F k‖ ^ 2) (‖F‖ ^ 2) at hparse
  have hcoeff : coefficient 1 d F = coefficient 1 d f :=
    funext (coefficient_congr_ae 1 d hf.coeFn_toLp)
  rw [hcoeff] at hparse
  have hmeas : AEStronglyMeasurable (coefficient 1 d f) count :=
    (measurable_of_countable _).aestronglyMeasurable
  have hnorm : eLpNorm (coefficient 1 d f) 2 count = ‖F‖ₑ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hmeas,
      ENNReal.toReal_ofNat, lintegral_count]
    have hpow (z : ℂ) : ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := by
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [hpow]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hparse.summable, hparse.tsum_eq,
      ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num [ofReal_norm]
  have h := hnorm.trans (Lp.enorm_toLp hf)
  exact ⟨memLp_iff.mpr (h.symm ▸ hf.eLpNorm_lt_top), h⟩

private theorem sumSpace_memLp_one {d : ℕ} (f : SumSpace (haar 1 d) 1 2) :
    MemLp (f : Torus 1 d →ₘ[haar 1 d] ℂ) 1 (haar 1 d) := by
  have hle : SumSpace (haar 1 d) 1 2 ≤ Lp.LpSubmodule ℂ ℂ 1 (haar 1 d) :=
    sup_le le_rfl (fun g hg => (Lp.memLp (⟨g, hg⟩ : Lp ℂ 2 (haar 1 d))).mono_exponent
      (by norm_num))
  exact Lp.memLp (⟨f, hle f.property⟩ : Lp ℂ 1 (haar 1 d))

private def coefficientClass (d : ℕ) (f : Torus 1 d → ℂ) :
    Frequency d →ₘ[count] ℂ :=
  AEEqFun.mk (coefficient 1 d f) (measurable_of_countable _).aestronglyMeasurable

private theorem coefficientClass_apply (d : ℕ) (f : Torus 1 d → ℂ) (k : Frequency d) :
    coefficientClass d f k = coefficient 1 d f k :=
  ae_count_iff.mp (AEEqFun.coeFn_mk _ _) k

private def coefficientOperator (d : ℕ) :
    SumSpace (haar 1 d) 1 2 →ₗ[ℂ] (Frequency d →ₘ[count] ℂ) where
  toFun f := coefficientClass d (f : Torus 1 d →ₘ[haar 1 d] ℂ)
  map_add' f g := by
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_add (coefficientClass d f.val) (coefficientClass d g.val)]
      with k hk
    rw [hk, Pi.add_apply, coefficientClass_apply, coefficientClass_apply, coefficientClass_apply]
    change coefficient 1 d (⇑(f.val + g.val)) k = _
    rw [coefficient_congr_ae 1 d (AEEqFun.coeFn_add f.val g.val)]
    change (∫ x, (f.val x + g.val x) * mode 1 d (-k) x ∂haar 1 d) =
      (∫ x, f.val x * mode 1 d (-k) x ∂haar 1 d) +
        (∫ x, g.val x * mode 1 d (-k) x ∂haar 1 d)
    simpa only [add_mul] using integral_add
      (integrable_mul_mode (memLp_one_iff_integrable.mp (sumSpace_memLp_one f)) (-k))
      (integrable_mul_mode (memLp_one_iff_integrable.mp (sumSpace_memLp_one g)) (-k))
  map_smul' c f := by
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_smul c (coefficientClass d f.val)] with k hk
    rw [RingHom.id_apply, hk, Pi.smul_apply, coefficientClass_apply, coefficientClass_apply]
    change coefficient 1 d (⇑(c • f.val)) k = _
    rw [coefficient_congr_ae 1 d (AEEqFun.coeFn_smul c f.val)]
    change (∫ x, (c • f.val x) * mode 1 d (-k) x ∂haar 1 d) =
      c • (∫ x, f.val x * mode 1 d (-k) x ∂haar 1 d)
    simpa only [smul_mul_assoc] using integral_smul c (fun x => f.val x * mode 1 d (-k) x)

private theorem coefficientOperator_ae {d : ℕ} (f : SumSpace (haar 1 d) 1 2) :
    coefficientOperator d f =ᵐ[count] coefficient 1 d (f : Torus 1 d →ₘ[haar 1 d] ℂ) :=
  AEEqFun.coeFn_mk _ _

private theorem coefficientOperator_endpoint_one (d : ℕ) :
    EndpointBound (coefficientOperator d) 1 ∞ 1 := by
  intro f hf
  have h := coefficient_bound_one (f : Torus 1 d →ₘ[haar 1 d] ℂ) hf
  exact ⟨h.1.ae_eq (coefficientOperator_ae f).symm, by
    simpa only [eLpNorm_congr_ae (coefficientOperator_ae f), ENNReal.ofReal_one, one_mul] using h.2⟩

private theorem coefficientOperator_endpoint_two {d : ℕ} (hd : 1 ≤ d) :
    EndpointBound (coefficientOperator d) 2 2 1 := by
  intro f hf
  have h := coefficient_bound_two hd _ hf
  exact ⟨h.1.ae_eq (coefficientOperator_ae f).symm, by
    rw [eLpNorm_congr_ae (coefficientOperator_ae f), h.2, ENNReal.ofReal_one, one_mul]⟩

private theorem interpolate_conjugate {p : ℝ≥0∞} (hp₁ : 1 < p) (hp₂ : p < 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Interpolates 1 2 p θ ∧
      Interpolates ∞ 2 (ENNReal.conjExponent p) θ := by
  let q := ENNReal.conjExponent p
  let : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp₁.le
  have ha : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp₁).ne'
  have hb : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.HolderConjugate.ne_zero q p)
  have hab : p⁻¹.toReal + q⁻¹.toReal = 1 := by
    rw [← ENNReal.toReal_add ha hb, ENNReal.HolderConjugate.inv_add_inv_eq_one p q,
      ENNReal.toReal_one]
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hap : (1 / 2 : ℝ) < p⁻¹.toReal := by
    have h := (ENNReal.toReal_lt_toReal (by simp : (2 : ℝ≥0∞)⁻¹ ≠ ∞) ha).mpr
      (ENNReal.inv_lt_inv.mpr hp₂)
    rwa [hhalf, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  have ha₁ : p⁻¹.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal ha ENNReal.one_ne_top).mpr
      (by simpa using ENNReal.inv_lt_inv.mpr hp₁ : p⁻¹ < 1)
  let θ := 2 * q⁻¹.toReal
  have hθ₀ : 0 < θ := by dsimp [θ]; linarith
  have hθ₁ : θ < 1 := by dsimp [θ]; linarith
  refine ⟨θ, hθ₀, hθ₁, ?_, ?_⟩
  · change p⁻¹ = ENNReal.ofReal (1 - θ) * 1⁻¹ + ENNReal.ofReal θ * 2⁻¹
    rw [inv_one, mul_one, hhalf, ← ENNReal.ofReal_mul hθ₀.le,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hθ₁.le) (by positivity), ← ENNReal.ofReal_toReal ha]
    congr 1
    dsimp [θ]
    linarith
  · change q⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * 2⁻¹
    rw [ENNReal.inv_top, mul_zero, zero_add, hhalf, ← ENNReal.ofReal_mul hθ₀.le,
      ← ENNReal.ofReal_toReal hb]
    congr 1
    dsimp [θ]
    ring

/-- Hausdorff–Young for the Fourier coefficients with respect to Haar probability measure. -/
theorem periodicHausdorffYoung : PeriodicHausdorffYoungSpec.Bound := by
  intro d hd p hp₁ hp₂ f hf
  rcases hp₁.eq_or_lt with rfl | hp₁
  · rw [ENNReal.HolderConjugate.conjExponent_eq (p := 1) (q := ∞)]
    exact coefficient_bound_one f hf
  rcases hp₂.eq_or_lt with rfl | hp₂
  · rw [ENNReal.HolderConjugate.conjExponent_eq (p := 2) (q := 2)]
    exact ⟨(coefficient_bound_two hd f hf).1, (coefficient_bound_two hd f hf).2.le⟩
  obtain ⟨θ, hθ₀, hθ₁, hpin, hqout⟩ := interpolate_conjugate hp₁ hp₂
  let F := hf.toLp f
  obtain ⟨hF, hmem, hnorm⟩ := AN06.Interpolation.riesz_thorin (haar 1 d)
    (count : Measure (Frequency d)) 1 2 ∞ 2 p (ENNReal.conjExponent p) θ 1 1
    hθ₀ hθ₁ zero_le_one zero_le_one hpin hqout (coefficientOperator d)
    (coefficientOperator_endpoint_one d) (coefficientOperator_endpoint_two hd) F
  have hae : coefficientOperator d ⟨(F : Torus 1 d →ₘ[haar 1 d] ℂ), hF⟩ =ᵐ[count]
      coefficient 1 d f :=
    (coefficientOperator_ae _).trans (ae_of_all _ (coefficient_congr_ae 1 d hf.coeFn_toLp))
  refine ⟨hmem.ae_eq hae, ?_⟩
  have hbound := (ENNReal.toReal_le_toReal hmem.eLpNorm_ne_top hf.eLpNorm_ne_top).mp (by
    simpa only [Real.one_rpow, one_mul, F, Lp.norm_toLp] using hnorm)
  exact (eLpNorm_congr_ae hae).ge.trans hbound

/-- A single character attains equality in periodic Hausdorff–Young. -/
theorem periodicHausdorffYoung_sharp : PeriodicHausdorffYoungSpec.Sharp := by
  intro d hd p hp₁ hp₂ k
  have hp : p ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hnorm : eLpNorm (mode 1 d k) p (haar 1 d) = 1 := by
    rw [eLpNorm_congr_norm_ae (mode 1 d k).continuous.aestronglyMeasurable
      (g := fun _ => (1 : ℂ)) aestronglyMeasurable_const
      (ae_of_all _ fun x => by rw [mode_norm, norm_one])]
    rw [eLpNorm_const (1 : ℂ) hp (IsProbabilityMeasure.ne_zero (haar 1 d)),
      measure_univ, ENNReal.one_rpow, mul_one, enorm_one]
  have hmem : MemLp (mode 1 d k) p (haar 1 d) := by
    rw [memLp_iff, hnorm]
    exact ENNReal.one_lt_top
  refine ⟨hmem, hnorm, ?_⟩
  change eLpNorm (coefficient 1 d (mode 1 d k)) (ENNReal.conjExponent p) count = 1
  apply le_antisymm
  · exact (periodicHausdorffYoung d hd p hp₁ hp₂ _ hmem).2.trans_eq hnorm
  · let : Fact (1 ≤ p) := ⟨hp₁⟩
    have hq := ENNReal.HolderConjugate.ne_zero (ENNReal.conjExponent p) p
    have hkk : coefficient 1 d (mode 1 d k) k = 1 := by
      change (∫ x, mode 1 d k x * mode 1 d (-k) x ∂haar 1 d) = 1
      simp_rw [mode_neg_eq_conj, Complex.mul_conj', mode_norm]
      simp
    simpa [hkk] using enorm_le_eLpNorm_count (coefficient 1 d (mode 1 d k)) k hq

end AN06.Fourier
