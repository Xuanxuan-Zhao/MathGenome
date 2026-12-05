import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.MultiresolutionData

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace AN06.Wavelets

/-- The normalized dyadic translate of an L² class. -/
abbrev dyadicTranslate := Specs.dyadicTranslate

/-- The integer translates of a function form a Hilbert basis of a given subspace. -/
abbrev IsTranslateBasis := Specs.IsTranslateBasis

/-- The orthonormal multiresolution axioms for spaces and a scaling function. -/
abbrev IsMultiresolution := Specs.IsMultiresolution

/-- The orthogonal detail subspace at a given scale. -/
abbrev detailSpace := Specs.detailSpace

/-- The scale-zero detail space has the integer translates of the given wavelet as a basis. -/
abbrev IsWavelet := Specs.IsWavelet

private theorem dyadicAffine_quasiMeasurePreserving (j k : ℤ) :
    QuasiMeasurePreserving (Specs.dyadicAffine j k) volume volume := by
  have h := Specs.dyadicAffine_measurePreserving j k
  refine ⟨h.measurable, ?_⟩
  rw [h.map_eq]
  exact Measure.AbsolutelyContinuous.rfl.smul_left _

/-- The dyadic translate formula holds almost everywhere for any representative of the input. -/
theorem dyadicTranslate_ae (j k : ℤ) (u : L2) (f : ℝ → ℂ) (hf : (u : ℝ → ℂ) =ᵐ[volume] f) :
    (dyadicTranslate j k u : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ => ((2 : ℝ) ^ ((j : ℝ) / 2)) • f ((2 : ℝ) ^ j * x - k) := by
  have hcoe : (dyadicTranslate j k u : ℝ → ℂ) =ᵐ[volume] Specs.dyadicTranslateFun j k u := by
    unfold dyadicTranslate Specs.dyadicTranslate
    exact MemLp.coeFn_toLp _
  exact hcoe.trans <| ((dyadicAffine_quasiMeasurePreserving j k).ae_eq_comp hf).mono
    fun x hx => congrArg (((2 : ℝ) ^ ((j : ℝ) / 2)) • ·) hx

theorem coe_dyadicTranslate (j k : ℤ) (u : L2) :
    (dyadicTranslate j k u : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ => ((2 : ℝ) ^ ((j : ℝ) / 2)) • u ((2 : ℝ) ^ j * x - k) :=
  dyadicTranslate_ae j k u u EventuallyEq.rfl

/-- The normalization cancels the Jacobian of the affine change of variables. -/
theorem norm_dyadicTranslate (j k : ℤ) (u : L2) : ‖dyadicTranslate j k u‖ = ‖u‖ := by
  let a : ℝ := (2 : ℝ) ^ j
  let c : ℝ := (2 : ℝ) ^ ((j : ℝ) / 2)
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hsqrt : Real.sqrt a = c := by
    change Real.sqrt ((2 : ℝ) ^ j) = (2 : ℝ) ^ ((j : ℝ) / 2)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp [div_eq_mul_inv]
  have hscale : ENNReal.ofReal a⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal = ENNReal.ofReal c⁻¹ := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one]
    norm_num only [ENNReal.toReal_ofNat]
    rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr ha),
      ← Real.sqrt_eq_rpow, Real.sqrt_inv, hsqrt]
  have hu := (Lp.memLp u).aestronglyMeasurable
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coe_dyadicTranslate j k u)]
  change (eLpNorm (c • ((u : ℝ → ℂ) ∘ Specs.dyadicAffine j k)) 2 volume).toReal =
    (eLpNorm u 2 volume).toReal
  rw [eLpNorm_const_smul, eLpNorm_comp_measurePreserving (hu.smul_measure _)
    (Specs.dyadicAffine_measurePreserving j k)]
  change (‖c‖ₑ * eLpNorm u 2 (ENNReal.ofReal a⁻¹ • volume)).toReal = _
  rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ _ hu,
    smul_eq_mul, hscale, Real.enorm_eq_ofReal hc.le, ← mul_assoc,
    ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- Dyadic translation as a complex-linear isometry of Lebesgue L². -/
def dyadicTranslateLinearIsometry (j k : ℤ) : L2 →ₗᵢ[ℂ] L2 where
  toFun := dyadicTranslate j k
  map_add' u v := by
    apply Lp.ext
    filter_upwards [dyadicTranslate_ae j k (u + v) (u + v) (Lp.coeFn_add u v),
      Lp.coeFn_add (dyadicTranslate j k u) (dyadicTranslate j k v),
      coe_dyadicTranslate j k u, coe_dyadicTranslate j k v] with x huv hout hu hv
    rw [huv, hout]
    change _ = dyadicTranslate j k u x + dyadicTranslate j k v x
    rw [hu, hv, Pi.add_apply, smul_add]
  map_smul' z u := by
    apply Lp.ext
    filter_upwards [dyadicTranslate_ae j k (z • u) (z • (u : ℝ → ℂ)) (Lp.coeFn_smul z u),
      Lp.coeFn_smul z (dyadicTranslate j k u), coe_dyadicTranslate j k u] with x hzu hout hu
    simp only [RingHom.id_apply]
    rw [hzu, hout, Pi.smul_apply, Pi.smul_apply, hu, smul_comm]
  norm_map' := norm_dyadicTranslate j k

theorem isometry_dyadicTranslate (j k : ℤ) : Isometry (dyadicTranslate j k) :=
  (dyadicTranslateLinearIsometry j k).isometry

@[simp]
theorem dyadicTranslate_zero_zero (u : L2) : dyadicTranslate 0 0 u = u := by
  apply Lp.ext
  simpa using coe_dyadicTranslate 0 0 u

/-- Applying a pure dilation shifts the scale of a normalized translate. -/
theorem dyadicTranslate_comp_dilation (j l k : ℤ) (u : L2) :
    dyadicTranslate j 0 (dyadicTranslate l k u) = dyadicTranslate (j + l) k u := by
  apply Lp.ext
  filter_upwards [dyadicTranslate_ae j 0 (dyadicTranslate l k u) _ (coe_dyadicTranslate l k u),
    coe_dyadicTranslate (j + l) k u] with x houter hsum
  rw [houter, hsum]
  simp only [Int.cast_zero, sub_zero, smul_smul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Int.cast_add, add_div, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [mul_left_comm ((2 : ℝ) ^ l), mul_assoc]

/-- The normalized dilation at scale j, with inverse at scale −j. -/
def dyadicDilation (j : ℤ) : L2 ≃ₗᵢ[ℂ] L2 :=
  LinearIsometryEquiv.ofLinearIsometry (dyadicTranslateLinearIsometry j 0)
    (dyadicTranslateLinearIsometry (-j) 0).toLinearMap
    (by
      ext1 u
      change dyadicTranslate j 0 (dyadicTranslate (-j) 0 u) = u
      rw [dyadicTranslate_comp_dilation, add_neg_cancel, dyadicTranslate_zero_zero])
    (by
      ext1 u
      change dyadicTranslate (-j) 0 (dyadicTranslate j 0 u) = u
      rw [dyadicTranslate_comp_dilation, neg_add_cancel, dyadicTranslate_zero_zero])

@[simp]
theorem dyadicDilation_apply (j : ℤ) (u : L2) :
    dyadicDilation j u = dyadicTranslate j 0 u :=
  rfl

@[simp]
theorem dyadicDilation_symm_apply (j : ℤ) (u : L2) :
    (dyadicDilation j).symm u = dyadicTranslate (-j) 0 u :=
  rfl

theorem IsMultiresolution.map_dyadicDilation {V : ℤ → Submodule ℂ L2} {φ : L2}
    (h : IsMultiresolution V φ) (j : ℤ) :
    (V 0).map (dyadicDilation j).toLinearEquiv.toLinearMap = V j :=
  SetLike.coe_injective (h.dilation j)

theorem IsMultiresolution.isClosed_detailSpace {V : ℤ → Submodule ℂ L2} {φ : L2}
    (h : IsMultiresolution V φ) (j : ℤ) : IsClosed (detailSpace V j : Set L2) :=
  (h.isClosed (j + 1)).inter (V j).isClosed_orthogonal

end AN06.Wavelets
