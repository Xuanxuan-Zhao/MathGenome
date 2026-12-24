import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtThinSolve
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtThinSpectrum
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcdefs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace YeChenII.ThinSolve

open ThinSpectrumSpec (Torus TorusL2 Frequency haar)
open Complex (I)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev mean := ThinSolveSpec.mean
abbrev constant := ThinSolveSpec.constant
abbrev lift := ThinSolveSpec.lift

private abbrev basis := AN06.Fourier.torusFourierBasis 1 2
private abbrev repr := basis.repr
private abbrev Coefficients := lp (fun _ : Frequency => ℂ) 2

/-- Conjugate a bounded diagonal operator by the torus Fourier isometry. -/
private def multiplier (m : Frequency → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ k, ‖m k‖ ≤ C) :
    TorusL2 →ₗ[ℂ] TorusL2 := by
  let A : Coefficients →ₗ[ℂ] Coefficients :=
    { toFun := fun f => ⟨fun k => m k * f k,
        (lp.memℓp ((C : ℂ) • f)).mono' fun k => by
          change ‖m k * f k‖ ≤ ‖(C : ℂ) * f k‖
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
          exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)⟩
      map_add' := fun f g => lp.ext (funext fun k => mul_add (m k) (f k) (g k))
      map_smul' := fun c f => lp.ext (funext fun k => by
        change m k * (c * f k) = c * (m k * f k)
        ring) }
  exact repr.symm.toLinearEquiv.toLinearMap.comp (A.comp repr.toLinearEquiv.toLinearMap)

@[simp] private theorem multiplier_repr (m : Frequency → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k, ‖m k‖ ≤ C) (w : TorusL2) (k : Frequency) :
    repr (multiplier m C hC hm w) k = m k * repr w k := by
  simp [multiplier]

private theorem mean_repr (w : TorusL2) : mean w = repr w 0 := by
  rw [AN06.Fourier.torusFourierBasis_repr]
  change (∫ t, w t ∂haar) = ∫ t, w t * AN06.Fourier.mode 1 2 (-(0 : Frequency)) t ∂haar
  simp only [neg_zero]
  congr with t
  have h : AN06.Fourier.mode 1 2 0 t = 1 := by
    change (∏ j : Fin 2, fourier (0 : ℤ) (t j)) = 1
    simp
  rw [h, mul_one]

private theorem constant_repr (c : ℂ) (k : Frequency) :
    repr (constant c) k = if k = 0 then c else 0 := by
  classical
  change repr (c • AN06.Fourier.modeL2 1 2 0) k = _
  rw [← AN06.Fourier.torusFourierBasis_apply, map_smul, basis.repr_self]
  by_cases h : k = 0
  · subst k
    simp
  · simp [h, lp.single_apply]

private def centered (w : TorusL2) := w - constant (mean w)

private theorem centered_repr (w : TorusL2) (k : Frequency) :
    repr (centered w) k = if k = 0 then 0 else repr w k := by
  classical
  rw [centered, map_sub, lp.coeFn_sub, Pi.sub_apply, constant_repr, mean_repr]
  split_ifs with h <;> simp [h]

private theorem hasSum_repr_sq (w : TorusL2) :
    HasSum (fun k => ‖repr w k‖ ^ 2) (‖w‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (repr w)

section Symbols

variable (D M : ℝ)

private def freqX (k : Frequency) : ℝ := (k 0 : ℝ) / D
private def freqY (k : Frequency) : ℝ := (k 1 : ℝ) / M

private def dxSymbol (k : Frequency) : ℂ := (↑(2 * Real.pi * freqX D k) : ℂ) * I
private def dySymbol (k : Frequency) : ℂ := (↑(2 * Real.pi * freqY M k) : ℂ) * I

private def barSymbol (k : Frequency) : ℂ :=
  (↑(-Real.pi * freqY M k) : ℂ) + (↑(Real.pi * freqX D k) : ℂ) * I

private def zSymbol (k : Frequency) : ℂ :=
  (↑(Real.pi * freqY M k) : ℂ) + (↑(Real.pi * freqX D k) : ℂ) * I

private theorem barSymbol_eq (k : Frequency) :
    barSymbol D M k = (dxSymbol D k + I * dySymbol M k) / 2 := by
  simp only [barSymbol, dxSymbol, dySymbol, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  have hi := Complex.I_mul_I
  calc
    _ = ((2 * (Real.pi : ℂ) * ↑(freqX D k)) * I +
          (I * I) * (2 * (Real.pi : ℂ) * ↑(freqY M k))) / 2 := by rw [hi]; ring
    _ = _ := by ring

private theorem zSymbol_eq (k : Frequency) :
    zSymbol D M k = (dxSymbol D k - I * dySymbol M k) / 2 := by
  simp only [zSymbol, dxSymbol, dySymbol, Complex.ofReal_mul, Complex.ofReal_ofNat]
  calc
    _ = ((2 * (Real.pi : ℂ) * ↑(freqX D k)) * I -
          (I * I) * (2 * (Real.pi : ℂ) * ↑(freqY M k))) / 2 := by
      rw [Complex.I_mul_I]
      ring
    _ = _ := by ring

private theorem symbols_sq (k : Frequency) :
    ‖dxSymbol D k‖ ^ 2 + ‖dySymbol M k‖ ^ 2 = 4 * ‖barSymbol D M k‖ ^ 2 := by
  simp [Complex.sq_norm, Complex.normSq_apply, dxSymbol, dySymbol, barSymbol]
  ring_nf
  simp only [sq_abs]
  ring

private theorem zSymbol_norm (k : Frequency) : ‖zSymbol D M k‖ = ‖barSymbol D M k‖ := by
  have h : ‖zSymbol D M k‖ ^ 2 = ‖barSymbol D M k‖ ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply, zSymbol, barSymbol]
  nlinarith [norm_nonneg (zSymbol D M k), norm_nonneg (barSymbol D M k)]

private theorem cast_abs_ge_one {n : ℤ} (hn : n ≠ 0) : 1 ≤ |(n : ℝ)| := by
  rcases lt_or_gt_of_ne hn with hn | hn
  · have h : n ≤ -1 := by omega
    have h' : (n : ℝ) ≤ -1 := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h : 1 ≤ n := by omega
    have h' : (1 : ℝ) ≤ n := by exact_mod_cast h
    exact h'.trans (le_abs_self _)

private theorem barSymbol_lower (hD : 0 < D) (hDM : D ≤ M) {k : Frequency} (hk : k ≠ 0) :
    Real.pi / M ≤ ‖barSymbol D M k‖ := by
  have hM := hD.trans_le hDM
  by_cases hx : k 0 = 0
  · have hy : k 1 ≠ 0 := by
      intro hy
      apply hk
      funext j
      fin_cases j <;> assumption
    calc
      _ ≤ Real.pi * (|(k 1 : ℝ)| / M) := by
        rw [← mul_div_assoc]
        gcongr
        simpa using mul_le_mul_of_nonneg_left (cast_abs_ge_one hy) Real.pi_pos.le
      _ = |(barSymbol D M k).re| := by
        simp [barSymbol, freqY, abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_pos hM]
      _ ≤ _ := Complex.abs_re_le_norm _
  · calc
      _ ≤ Real.pi / D := div_le_div_of_nonneg_left Real.pi_pos.le hD hDM
      _ ≤ Real.pi * (|(k 0 : ℝ)| / D) := by
        rw [← mul_div_assoc]
        gcongr
        simpa using mul_le_mul_of_nonneg_left (cast_abs_ge_one hx) Real.pi_pos.le
      _ = |(barSymbol D M k).im| := by
        simp [barSymbol, freqX, abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_pos hD]
      _ ≤ _ := Complex.abs_im_le_norm _

private theorem barSymbol_ne (hD : 0 < D) (hDM : D ≤ M) {k : Frequency} (hk : k ≠ 0) :
    barSymbol D M k ≠ 0 :=
  norm_pos_iff.mp ((div_pos Real.pi_pos (hD.trans_le hDM)).trans_le
    (barSymbol_lower D M hD hDM hk))

end Symbols


section Operators

variable (D M : ℝ) (hD : 0 < D) (hDM : D ≤ M)

include hD hDM in
private theorem inverse_bound (k : Frequency) : ‖(barSymbol D M k)⁻¹‖ ≤ M / Real.pi := by
  classical
  by_cases hk : k = 0
  · subst k
    simpa [barSymbol, freqX, freqY] using (div_nonneg (hD.trans_le hDM).le Real.pi_pos.le)
  · rw [norm_inv, ← inv_div]
    exact inv_anti₀ (div_pos Real.pi_pos (hD.trans_le hDM)) (barSymbol_lower D M hD hDM hk)

private theorem x_bound (k : Frequency) : ‖dxSymbol D k / barSymbol D M k‖ ≤ 2 := by
  by_cases hz : barSymbol D M k = 0
  · simp [hz]
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz)]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [symbols_sq D M k, sq_nonneg ‖dySymbol M k‖]

private theorem y_bound (k : Frequency) : ‖dySymbol M k / barSymbol D M k‖ ≤ 2 := by
  by_cases hz : barSymbol D M k = 0
  · simp [hz]
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz)]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [symbols_sq D M k, sq_nonneg ‖dxSymbol D k‖]

private def solutionMap : TorusL2 →ₗ[ℂ] TorusL2 :=
  multiplier (fun k => (barSymbol D M k)⁻¹) (M / Real.pi)
    (div_nonneg (hD.trans_le hDM).le Real.pi_pos.le) (inverse_bound D M hD hDM)

private def xMap : TorusL2 →ₗ[ℂ] TorusL2 :=
  multiplier (fun k => dxSymbol D k / barSymbol D M k) 2 (by norm_num) (x_bound D M)

private def yMap : TorusL2 →ₗ[ℂ] TorusL2 :=
  multiplier (fun k => dySymbol M k / barSymbol D M k) 2 (by norm_num) (y_bound D M)

private theorem xMap_repr (w : TorusL2) (k : Frequency) :
    repr (xMap D M w) k = dxSymbol D k * repr (solutionMap D M hD hDM w) k := by
  simp only [xMap, solutionMap, multiplier_repr, div_eq_mul_inv, mul_assoc]

private theorem yMap_repr (w : TorusL2) (k : Frequency) :
    repr (yMap D M w) k = dySymbol M k * repr (solutionMap D M hD hDM w) k := by
  simp only [yMap, solutionMap, multiplier_repr, div_eq_mul_inv, mul_assoc]

private theorem solution_mean (w : TorusL2) : mean (solutionMap D M hD hDM w) = 0 := by
  rw [mean_repr]
  simp [solutionMap, barSymbol, freqX, freqY]

private theorem solution_norm (w : TorusL2) :
    ‖solutionMap D M hD hDM w‖ ≤ (M / Real.pi) * ‖centered w‖ := by
  classical
  have hc : ‖((M / Real.pi : ℝ) : ℂ)‖ = M / Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (hD.trans_le hDM).le Real.pi_pos.le)]
  rw [← repr.norm_map (solutionMap D M hD hDM w), ← repr.norm_map (centered w), ← hc,
    ← norm_smul ((M / Real.pi : ℝ) : ℂ)]
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro k
  change ‖repr (solutionMap D M hD hDM w) k‖ ≤
    ‖((M / Real.pi : ℝ) : ℂ) * repr (centered w) k‖
  rw [solutionMap, multiplier_repr, centered_repr]
  by_cases hk : k = 0
  · subst k
    simp [barSymbol, freqX, freqY]
  · rw [ite_eq_right hk, norm_mul, norm_mul, hc]
    exact mul_le_mul_of_nonneg_right (inverse_bound D M hD hDM k) (norm_nonneg _)

include hD hDM in
private theorem gradient_norm (w : TorusL2) :
    Real.sqrt (‖xMap D M w‖ ^ 2 + ‖yMap D M w‖ ^ 2) = 2 * ‖centered w‖ := by
  have h := (hasSum_repr_sq (xMap D M w)).add (hasSum_repr_sq (yMap D M w))
  have hs := (hasSum_repr_sq (centered w)).mul_left 4
  have he : ‖xMap D M w‖ ^ 2 + ‖yMap D M w‖ ^ 2 = 4 * ‖centered w‖ ^ 2 := by
    apply h.unique
    apply hs.congr_fun
    intro k
    simp only [centered_repr, xMap, yMap, multiplier_repr]
    split_ifs with hk
    · subst k
      simp [dxSymbol, dySymbol, freqX, freqY]
    · have hn := norm_pos_iff.mpr (barSymbol_ne D M hD hDM hk)
      simp only [norm_mul, norm_div, mul_pow, div_pow]
      rw [← add_mul, ← add_div, symbols_sq]
      field_simp
  rw [he, show (4 : ℝ) * ‖centered w‖ ^ 2 = (2 * ‖centered w‖) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

private def sMultiplier (k : Frequency) : ℂ :=
  if k = 0 then -1 else zSymbol D M k / barSymbol D M k

include hD hDM in
private theorem sMultiplier_norm (k : Frequency) : ‖sMultiplier D M k‖ = 1 := by
  unfold sMultiplier
  split_ifs with hk
  · simp
  · rw [norm_div, zSymbol_norm, div_self (norm_ne_zero_iff.mpr (barSymbol_ne D M hD hDM hk))]

private def isometryMap : TorusL2 →ₗᵢ[ℂ] TorusL2 where
  toLinearMap := multiplier (sMultiplier D M) 1 zero_le_one
    (fun k => (sMultiplier_norm D M hD hDM k).le)
  norm_map' w := by
    have h : ‖multiplier (sMultiplier D M) 1 zero_le_one
          (fun k => (sMultiplier_norm D M hD hDM k).le) w‖ ^ 2 = ‖w‖ ^ 2 := by
      apply (hasSum_repr_sq _).unique
      convert hasSum_repr_sq w using 1
      ext k
      rw [multiplier_repr, norm_mul, sMultiplier_norm D M hD hDM, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

include hD hDM in
private theorem torus_bar (w : TorusL2) :
    (2 : ℂ)⁻¹ • (xMap D M w + I • yMap D M w) = centered w := by
  apply repr.injective
  apply lp.ext
  funext k
  simp only [map_smul, map_add, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_add,
    Pi.add_apply, xMap, yMap, multiplier_repr, centered_repr]
  split_ifs with hk
  · subst k
    simp [dxSymbol, dySymbol, freqX, freqY]
  · have hb := barSymbol_ne D M hD hDM hk
    rw [show (2 : ℂ)⁻¹ * (dxSymbol D k / barSymbol D M k * repr w k +
        I * (dySymbol M k / barSymbol D M k * repr w k)) =
        ((dxSymbol D k + I * dySymbol M k) / 2) / barSymbol D M k * repr w k by ring,
        ← barSymbol_eq, div_self hb, one_mul]

private theorem torus_z (w : TorusL2) :
    isometryMap D M hD hDM w =
      -constant (mean w) + (2 : ℂ)⁻¹ • (xMap D M w - I • yMap D M w) := by
  apply repr.injective
  apply lp.ext
  funext k
  change repr (multiplier (sMultiplier D M) 1 zero_le_one (fun j => (sMultiplier_norm D M hD hDM j).le) w) k = _
  simp only [multiplier_repr, map_add, map_neg, map_sub, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, lp.coeFn_add, Pi.add_apply, lp.coeFn_neg, Pi.neg_apply,
    lp.coeFn_sub, Pi.sub_apply, constant_repr, xMap, yMap, multiplier_repr, sMultiplier]
  split_ifs with hk
  · subst k
    simp [dxSymbol, dySymbol, freqX, freqY, mean_repr]
  · rw [show (2 : ℂ)⁻¹ * (dxSymbol D k / barSymbol D M k * repr w k -
        I * (dySymbol M k / barSymbol D M k * repr w k)) =
        ((dxSymbol D k - I * dySymbol M k) / 2) / barSymbol D M k * repr w k by ring,
        ← zSymbol_eq]
    simp

end Operators


section PlaneLift

open Metric

private def planeQuotient (D M : ℝ) (z : ℂ) : Torus :=
  ThinSpectrum.quotient D M ![z.re, z.im]

private def planeCell (D M : ℝ) : Set ℂ :=
  {z | z.re ∈ Ico 0 D ∧ z.im ∈ Ico 0 M}

private def shift (D M : ℝ) (k : ℤ × ℤ) : ℂ :=
  ⟨(k.1 : ℝ) * D, (k.2 : ℝ) * M⟩

private def tile (D M : ℝ) (k : ℤ × ℤ) : Set ℂ :=
  (fun z => z - shift D M k) ⁻¹' planeCell D M

variable (D M : ℝ) (hD : 0 < D) (hDM : D ≤ M)

private theorem planeCell_measurable : MeasurableSet (planeCell D M) :=
  (Complex.continuous_re.measurable measurableSet_Ico).inter
    (Complex.continuous_im.measurable measurableSet_Ico)

include hD hDM in
private theorem planeQuotient_measurable : Measurable (planeQuotient D M) :=
  (ThinSpectrum.quotientMeasurePreserving D M hD hDM).measurable.comp
    Complex.measurableEquivPi.measurable

include hD hDM in
private theorem quotient_shift (k : ℤ × ℤ) (z : ℂ) :
    planeQuotient D M (z + shift D M k) = planeQuotient D M z := by
  let v : Frequency := ![k.1, k.2]
  have hv := ThinSpectrum.quotient_add_lattice D M hD hDM ![z.re, z.im] v
  have he : ![(z + shift D M k).re, (z + shift D M k).im] =
      (fun j => ![z.re, z.im] j + (v j : ℝ) * ThinSpectrum.lengths D M j) := by
    funext j
    fin_cases j <;> simp [shift, v, ThinSpectrumSpec.lengths]
  unfold planeQuotient
  rw [he]
  exact hv

include hD hDM in
private theorem map_restrict_tile (k : ℤ × ℤ) :
    (volume.restrict (tile D M k)).map (planeQuotient D M) =
      ENNReal.ofReal (D * M) • haar := by
  let C : ℝ≥0∞ := ENNReal.ofReal (D * M)
  have hDMpos : 0 < D * M := mul_pos hD (hD.trans_le hDM)
  have hq : MeasurePreserving (planeQuotient D M)
      (ENNReal.ofReal (D * M)⁻¹ • volume.restrict (planeCell D M)) haar :=
    (ThinSpectrum.quotientMeasurePreserving D M hD hDM).comp
      (ThinSpectrum.complexCell_measurePreserving D M)
  have hc : (volume.restrict (planeCell D M)).map (planeQuotient D M) = C • haar := by
    have he : (ENNReal.ofReal (D * M)⁻¹) •
        (volume.restrict (planeCell D M)).map (planeQuotient D M) = haar := by
      rw [← Measure.map_smul _ hq.measurable.aemeasurable]
      exact hq.map_eq
    rw [← he, smul_smul, ← ENNReal.ofReal_mul hDMpos.le,
      mul_inv_cancel₀ hDMpos.ne', ENNReal.ofReal_one, one_smul]
  let τ : ℂ → ℂ := fun z => z - shift D M k
  have hτ : MeasurePreserving τ (volume : Measure ℂ) volume := by
    simpa [τ, sub_eq_add_neg] using
      measurePreserving_add_right (volume : Measure ℂ) (-shift D M k)
  have hmap : (volume.restrict (tile D M k)).map τ = volume.restrict (planeCell D M) := by
    rw [tile, ← Measure.restrict_map hτ.measurable (planeCell_measurable D M), hτ.map_eq]
  have he : planeQuotient D M ∘ τ = planeQuotient D M := by
    funext z
    simpa [τ] using (quotient_shift D M hD hDM k (z - shift D M k)).symm
  rw [← he, ← Measure.map_map hq.measurable hτ.measurable, hmap, hc]

private def tileIndex (D M : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊z.re / D⌋, ⌊z.im / M⌋)

private theorem mem_tileIndex (hM : 0 < M) (hD : 0 < D) (z : ℂ) :
    z ∈ tile D M (tileIndex D M z) := by
  have hx₁ := (le_div_iff₀ hD).mp (Int.floor_le (z.re / D))
  have hx₂ := (div_lt_iff₀ hD).mp (Int.lt_floor_add_one (z.re / D))
  have hy₁ := (le_div_iff₀ hM).mp (Int.floor_le (z.im / M))
  have hy₂ := (div_lt_iff₀ hM).mp (Int.lt_floor_add_one (z.im / M))
  change (z.re - (⌊z.re / D⌋ : ℤ) * D ∈ Ico 0 D) ∧
    (z.im - (⌊z.im / M⌋ : ℤ) * M ∈ Ico 0 M)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

include hD hDM in
private theorem planeQuotient_qmp : QuasiMeasurePreserving (planeQuotient D M) volume haar := by
  refine ⟨planeQuotient_measurable D M hD hDM, Measure.AbsolutelyContinuous.mk ?_⟩
  intro A hAm hA
  have hzero (k : ℤ × ℤ) :
      (volume.restrict (tile D M k)) (planeQuotient D M ⁻¹' A) = 0 := by
    have hmap : ((volume.restrict (tile D M k)).map (planeQuotient D M)) A = 0 := by
      rw [map_restrict_tile D M hD hDM, Measure.smul_apply, hA, smul_zero]
    exact le_antisymm ((Measure.le_map_apply (planeQuotient_measurable D M hD hDM).aemeasurable _).trans_eq
      hmap) bot_le
  have hcover : (⋃ k, tile D M k) = univ := by
    apply eq_univ_of_forall
    intro z
    exact mem_iUnion_of_mem (tileIndex D M z) (mem_tileIndex D M (hD.trans_le hDM) hD z)
  have hle : (volume : Measure ℂ) ≤ Measure.sum (fun k => volume.restrict (tile D M k)) := by
    simpa only [hcover, Measure.restrict_univ] using
      (Measure.restrict_iUnion_le (μ := (volume : Measure ℂ)) (s := tile D M))
  rw [Measure.map_apply (planeQuotient_measurable D M hD hDM) hAm]
  apply le_antisymm ((hle _).trans_eq ?_) bot_le
  rw [Measure.sum_apply _ ((planeQuotient_measurable D M hD hDM) hAm)]
  simp [hzero]

include hD hDM in
/-- A bounded region meets finitely many physical tiles. Its pushforward is dominated by a finite multiple of Haar measure. -/
private theorem map_restrict_bounded {K : Set ℂ} (hK : Bornology.IsBounded K) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      (volume.restrict K).map (planeQuotient D M) ≤ C • haar := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  have hM := hD.trans_le hDM
  classical
  let F := (Finset.Icc ⌊-R / D⌋ ⌊R / D⌋).product (Finset.Icc ⌊-R / M⌋ ⌊R / M⌋)
  have hcover : K ⊆ ⋃ k : (↑F : Set (ℤ × ℤ)), tile D M k := by
    intro z hz
    have hzn : ‖z‖ ≤ R := by simpa using hR hz
    have hx := abs_le.mp ((Complex.abs_re_le_norm z).trans hzn)
    have hy := abs_le.mp ((Complex.abs_im_le_norm z).trans hzn)
    have hi : tileIndex D M z ∈ F := by
      change (⌊z.re / D⌋, ⌊z.im / M⌋) ∈
        (Finset.Icc ⌊-R / D⌋ ⌊R / D⌋).product (Finset.Icc ⌊-R / M⌋ ⌊R / M⌋)
      rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨Int.floor_mono (div_le_div_of_nonneg_right hx.1 hD.le),
        Int.floor_mono (div_le_div_of_nonneg_right hx.2 hD.le)⟩,
        ⟨Int.floor_mono (div_le_div_of_nonneg_right hy.1 hM.le),
        Int.floor_mono (div_le_div_of_nonneg_right hy.2 hM.le)⟩⟩
    exact mem_iUnion_of_mem ⟨tileIndex D M z, hi⟩ (mem_tileIndex D M hM hD z)
  let C : ℝ≥0∞ := (Fintype.card (↑F : Set (ℤ × ℤ)) : ℝ≥0∞) * ENNReal.ofReal (D * M)
  refine ⟨C, ENNReal.mul_ne_top (by simp) (by simp), ?_⟩
  have hle : volume.restrict K ≤ Measure.sum (fun k : (↑F : Set (ℤ × ℤ)) =>
      volume.restrict (tile D M k)) :=
    (Measure.restrict_mono_set _ hcover).trans Measure.restrict_iUnion_le
  have hm := planeQuotient_measurable D M hD hDM
  refine (Measure.map_mono hle hm).trans_eq ?_
  rw [Measure.map_sum hm.aemeasurable]
  simp_rw [map_restrict_tile D M hD hDM]
  ext A hA
  simp [C, nsmul_eq_mul, mul_assoc]

private def localLift {K : Set ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hle : (volume.restrict K).map (planeQuotient D M) ≤ C • haar)
    (hm : Measurable (planeQuotient D M)) : TorusL2 →L[ℝ] Lp ℂ 2 (volume.restrict K) :=
  ((Lp.compMeasurePreservingₗᵢ ℝ (planeQuotient D M) ⟨hm, rfl⟩).toContinuousLinearMap).comp
    (Lp.LpToLpOfMeasureLeSMul hC hle)

private theorem localLift_ae {K : Set ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hle : (volume.restrict K).map (planeQuotient D M) ≤ C • haar)
    (hm : Measurable (planeQuotient D M)) (w : TorusL2) :
    (localLift D M hC hle hm w : ℂ → ℂ) =ᵐ[volume.restrict K] lift D M w := by
  let hmp : MeasurePreserving (planeQuotient D M) (volume.restrict K)
      ((volume.restrict K).map (planeQuotient D M)) := ⟨hm, rfl⟩
  exact (Lp.coeFn_compMeasurePreserving (Lp.LpToLpOfMeasureLeSMul hC hle w) hmp).trans
    (hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_LpToLpOfMeasureLeSMul hC hle w))

include hD hDM in
private theorem lift_memLp (w : TorusL2) {K : Set ℂ} (hK : Bornology.IsBounded K) :
    MemLp (lift D M w) 2 (volume.restrict K) := by
  obtain ⟨C, hC, hle⟩ := map_restrict_bounded D M hD hDM hK
  exact (Lp.memLp (localLift D M hC hle (planeQuotient_measurable D M hD hDM) w)).ae_eq
    (localLift_ae D M hC hle (planeQuotient_measurable D M hD hDM) w)

end PlaneLift


private theorem constant_ae (c : ℂ) : (constant c : Torus → ℂ) =ᵐ[haar] fun _ => c := by
  change ((c • AN06.Fourier.modeL2 1 2 0 : TorusL2) : Torus → ℂ) =ᵐ[haar] _
  filter_upwards [Lp.coeFn_smul c (AN06.Fourier.modeL2 1 2 0),
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) haar (AN06.Fourier.mode 1 2 0)]
    with t h₁ h₂
  change ((c • AN06.Fourier.modeL2 1 2 0 : TorusL2) : Torus → ℂ) t =
    c • AN06.Fourier.modeL2 1 2 0 t at h₁
  have he : AN06.Fourier.mode 1 2 0 t = 1 := by
    change (∏ j : Fin 2, fourier (0 : ℤ) (t j)) = 1
    simp
  change AN06.Fourier.modeL2 1 2 0 t = AN06.Fourier.mode 1 2 0 t at h₂
  rw [h₁, h₂, he, smul_eq_mul, mul_one]

section PlaneEquations

variable (D M : ℝ) (hD : 0 < D) (hDM : D ≤ M)

include hD hDM in
private theorem plane_bar (w : TorusL2) :
    ∀ᵐ z ∂(volume : Measure ℂ),
      wirtingerBar (lift D M (xMap D M w) z) (lift D M (yMap D M w) z) =
        lift D M w z - mean w := by
  refine (planeQuotient_qmp D M hD hDM).ae
    (p := fun t => wirtingerBar (xMap D M w t) (yMap D M w t) = w t - mean w) ?_
  let x := xMap D M w
  let y := yMap D M w
  let c := constant (mean w)
  have h := congrArg (fun f : TorusL2 => (f : Torus → ℂ)) (torus_bar D M hD hDM w)
  filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹ (x + I • y), Lp.coeFn_add x (I • y),
    Lp.coeFn_smul I y, Lp.coeFn_sub w c, constant_ae (mean w)] with t h₁ h₂ h₃ h₄ hc
  change wirtingerBar (x t) (y t) = w t - mean w
  have he := congrFun h t
  change ((2 : ℂ)⁻¹ • (x + I • y) : TorusL2) t = (w - c) t at he
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply] at h₁ h₂ h₃ h₄
  change c t = mean w at hc
  rw [h₁, h₂, h₃, h₄, hc] at he
  simpa [QcSpec.wirtingerBar, div_eq_mul_inv, mul_comm] using he

include hD hDM in
private theorem plane_z (w : TorusL2) :
    ∀ᵐ z ∂(volume : Measure ℂ), lift D M (isometryMap D M hD hDM w) z =
      -mean w + wirtingerZ (lift D M (xMap D M w) z) (lift D M (yMap D M w) z) := by
  refine (planeQuotient_qmp D M hD hDM).ae
    (p := fun t => isometryMap D M hD hDM w t =
      -mean w + wirtingerZ (xMap D M w t) (yMap D M w t)) ?_
  let x := xMap D M w
  let y := yMap D M w
  let c := constant (mean w)
  filter_upwards [Lp.coeFn_add (-c) ((2 : ℂ)⁻¹ • (x - I • y)), Lp.coeFn_neg c,
    Lp.coeFn_smul (2 : ℂ)⁻¹ (x - I • y), Lp.coeFn_sub x (I • y),
    Lp.coeFn_smul I y, constant_ae (mean w)] with t h₁ h₂ h₃ h₄ h₅ hc
  change isometryMap D M hD hDM w t = -mean w + wirtingerZ (x t) (y t)
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h₁ h₂ h₃ h₄ h₅
  change c t = mean w at hc
  rw [torus_z D M hD hDM, h₁, h₂, h₃, h₄, h₅, hc]
  simp [QcSpec.wirtingerZ, div_eq_mul_inv, mul_comm]

end PlaneEquations


section WeakDerivative

variable (D M : ℝ) (hD : 0 < D) (hDM : D ≤ M)

private def phase (k : Frequency) : ℂ →L[ℝ] ℂ :=
  dxSymbol D k • (Complex.ofRealCLM.comp Complex.reCLM) +
    dySymbol M k • (Complex.ofRealCLM.comp Complex.imCLM)

private def planeMode (k : Frequency) (z : ℂ) : ℂ := Complex.exp (phase D M k z)

private theorem planeMode_eq (k : Frequency) (z : ℂ) :
    AN06.Fourier.mode 1 2 k (planeQuotient D M z) = planeMode D M k z := by
  rw [planeQuotient, ThinSpectrum.modeFormula]
  change Complex.exp _ = Complex.exp _
  congr 1
  simp only [phase, dxSymbol, dySymbol, freqX, freqY,
    add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, smul_eq_mul]
  ring

private def planePoly (w : TorusL2) (s : Finset Frequency) (z : ℂ) : ℂ :=
  ∑ k ∈ s, repr w k * planeMode D M k z

private def partialSum (w : TorusL2) (s : Finset Frequency) : TorusL2 :=
  ∑ k ∈ s, repr w k • basis k

private theorem partialSum_tendsto (w : TorusL2) :
    Tendsto (partialSum w) atTop (𝓝 w) :=
  basis.hasSum_repr w

include hD hDM in
private theorem partialSum_lift_ae (w : TorusL2) (s : Finset Frequency) :
    lift D M (partialSum w s) =ᵐ[(volume : Measure ℂ)] planePoly D M w s := by
  have he (k : Frequency) :
      (⇑(basis k) : Torus → ℂ) =ᵐ[haar] (AN06.Fourier.mode 1 2 k : Torus → ℂ) := by
    rw [AN06.Fourier.torusFourierBasis_apply]
    exact ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) haar (AN06.Fourier.mode 1 2 k)
  have hp : (⇑(partialSum w s) : Torus → ℂ) =ᵐ[haar] fun t =>
      ∑ k ∈ s, repr w k * AN06.Fourier.mode 1 2 k t := by
    have hs : (∑ k ∈ s, (⇑(repr w k • basis k) : Torus → ℂ)) =ᵐ[haar]
        (∑ k ∈ s, fun t => repr w k * AN06.Fourier.mode 1 2 k t) :=
      eventuallyEq_sum fun k _ => (Lp.coeFn_smul _ _).trans
        ((he k).fun_comp (fun a => repr w k * a))
    exact (Lp.coeFn_finsetSum s _).trans
      (hs.trans (Eventually.of_forall fun t => Finset.sum_apply t s _))
  apply ((planeQuotient_qmp D M hD hDM).ae_eq_comp hp).trans
  exact Eventually.of_forall fun z => Finset.sum_congr rfl fun k _ =>
    congrArg (repr w k * ·) (planeMode_eq D M k z)

private theorem planePoly_hasFDerivAt (w : TorusL2) (s : Finset Frequency) (z : ℂ) :
    HasFDerivAt (planePoly D M w s)
      (∑ k ∈ s, (repr w k * planeMode D M k z) • phase D M k) z := by
  apply HasFDerivAt.fun_sum
  intro k _
  simpa only [planeMode, mul_smul] using
    (((phase D M k).hasFDerivAt (x := z)).cexp.const_mul (repr w k))

private theorem planePoly_continuous (w : TorusL2) (s : Finset Frequency) :
    Continuous (planePoly D M w s) := by
  apply Differentiable.continuous (𝕜 := ℝ)
  exact fun z => (planePoly_hasFDerivAt D M w s z).differentiableAt

private theorem planePoly_deriv (e : ℂ) (u v : TorusL2)
    (hv : ∀ k, repr v k = phase D M k e * repr u k) (s : Finset Frequency) :
    planePartial e (planePoly D M u s) = planePoly D M v s := by
  funext z
  change fderiv ℝ (planePoly D M u s) z e = _
  rw [(planePoly_hasFDerivAt D M u s z).fderiv]
  simp only [sum_apply, smul_apply,
    smul_eq_mul, planePoly, hv]
  apply Finset.sum_congr rfl
  intro k _
  ring

include hD hDM in
/-- Restrict to a compact containing the test support and pass to the limit using the continuous local pullback and the L² pairing. -/
private theorem test_limit {χ : ℂ → ℂ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    {K : Set ℂ} (hK : IsCompact K) (hs : tsupport χ ⊆ K) (w : TorusL2) :
    Tendsto (fun s => ∫ z, planePoly D M w s z * χ z) atTop
      (𝓝 (∫ z, lift D M w z * χ z)) := by
  obtain ⟨C, hC, hle⟩ := map_restrict_bounded D M hD hDM hK.isBounded
  let L := localLift D M hC hle (planeQuotient_measurable D M hD hDM)
  let f : ℂ → ℂ := fun z => star (χ z)
  have hf : MemLp f 2 (volume.restrict K) := by
    refine MemLp.mono_measure (μ := volume) Measure.restrict_le_self ?_
    apply (Complex.continuous_conj.comp hχ).memLp_of_hasCompactSupport
    exact hcχ.comp_left (map_zero _)
  let F := hf.toLp f
  let pair : TorusL2 → ℂ := fun g => inner ℂ F (L g)
  have hpair : Continuous pair := continuous_const.inner L.continuous
  have hpair_eq (g : TorusL2) : pair g = ∫ z, lift D M g z * χ z := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := K) (fun z hz => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (fun hz' => hz (hs hz'))))]
    change inner ℂ F (L g) = ∫ z in K, lift D M g z * χ z
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,
      localLift_ae D M hC hle (planeQuotient_measurable D M hD hDM) g] with z hz₁ hz₂
    change inner ℂ (F z) (L g z) = _
    rw [hz₁, hz₂, RCLike.inner_apply']
    simp [f, mul_comm]
  have ht := (hpair.tendsto w).comp (partialSum_tendsto w)
  rw [hpair_eq] at ht
  refine ht.congr fun s => ?_
  change pair (partialSum w s) = _
  rw [hpair_eq]
  exact integral_congr_ae ((partialSum_lift_ae D M hD hDM w s).mul ae_eq_rfl)

include hD hDM in
private theorem lift_locallyIntegrable (w : TorusL2) :
    LocallyIntegrable (lift D M w) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (lift_memLp D M hD hDM w hK.isBounded).integrable (by norm_num)

include hD hDM in
private theorem weakPartial_lift (e : ℂ) (u v : TorusL2)
    (hv : ∀ k, repr v k = phase D M k e * repr u k) :
    HasWeakPartial univ e (lift D M u) (lift D M v) := by
  refine ⟨isOpen_univ, (lift_locallyIntegrable D M hD hDM u).locallyIntegrableOn _,
    (lift_locallyIntegrable D M hD hDM v).locallyIntegrableOn _, ?_⟩
  intro φ _
  let K := tsupport (φ : ℂ → ℂ)
  have hK : IsCompact K := φ.hasCompactSupport
  have hc' : Continuous (planePartial e φ) := by
    change Continuous (fun z => fderiv ℝ φ z e)
    exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs' : tsupport (planePartial e φ) ⊆ K := tsupport_fderiv_apply_subset ℝ e
  have hk' : HasCompactSupport (planePartial e φ) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hs'
  have h₁ := test_limit D M hD hDM φ.continuous φ.hasCompactSupport hK subset_rfl v
  have h₂ := (test_limit D M hD hDM hc' hk' hK hs' u).neg
  have hparts (s : Finset Frequency) :
      (∫ z, planePoly D M v s z * φ z) =
        -(∫ z, planePoly D M u s z * planePartial e φ z) := by
    have hp := planePoly_continuous D M u s
    have h' := planePoly_deriv D M e u v hv s
    have hInt₁ : Integrable (fun z => fderiv ℝ (planePoly D M u s) z e * φ z) volume := by
      change Integrable (fun z => planePartial e (planePoly D M u s) z * φ z) volume
      rw [h']
      exact ((planePoly_continuous D M v s).mul φ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_left φ.hasCompactSupport)
    have hInt₂ : Integrable (fun z => planePoly D M u s z * planePartial e φ z) volume :=
      (hp.mul hc').integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hk')
    have hInt₃ : Integrable (fun z => planePoly D M u s z * φ z) volume :=
      (hp.mul φ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left φ.hasCompactSupport)
    have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hInt₁ hInt₂ hInt₃
      (fun z _ => (planePoly_hasFDerivAt D M u s z).differentiableAt)
      (fun z _ => φ.contDiff.differentiable (by simp) z)
    change (∫ z, planePoly D M u s z * planePartial e φ z) =
      -(∫ z, planePartial e (planePoly D M u s) z * φ z) at hi
    rw [h'] at hi
    rw [hi, neg_neg]
  simp only [QcSpec.planeTestPairing, Measure.restrict_univ]
  exact tendsto_nhds_unique h₁ (h₂.congr fun s => (hparts s).symm)

end WeakDerivative

theorem solve : ThinSolveSpec.solve_type := by
  intro D M hD hDM
  refine ⟨solutionMap D M hD hDM, xMap D M, yMap D M, isometryMap D M hD hDM,
    fun w => ⟨solution_mean D M hD hDM w, solution_norm D M hD hDM w,
      gradient_norm D M hD hDM w, ?_, plane_bar D M hD hDM w, plane_z D M hD hDM w⟩⟩
  refine ⟨fun K hK _ => lift_memLp D M hD hDM _ hK.isBounded,
    fun K hK _ => lift_memLp D M hD hDM _ hK.isBounded,
    fun K hK _ => lift_memLp D M hD hDM _ hK.isBounded,
    weakPartial_lift D M hD hDM 1 _ _ (fun k => ?_),
    weakPartial_lift D M hD hDM I _ _ (fun k => ?_)⟩
  · rw [xMap_repr D M hD hDM]
    simp [phase]
  · rw [yMap_repr D M hD hDM]
    simp [phase]

end YeChenII.ThinSolve
