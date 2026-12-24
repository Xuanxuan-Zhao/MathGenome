import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtThinSpectrum
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Disk
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace YeChenII.ThinSpectrum

open ThinSpectrumSpec (Point Frequency Torus haar CellL2 TorusL2)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev lengths := ThinSpectrumSpec.lengths
abbrev cell := ThinSpectrumSpec.cell
abbrev cellArea := ThinSpectrumSpec.cellArea
abbrev quotient := ThinSpectrumSpec.quotient
abbrev mode := ThinSpectrumSpec.mode
abbrev coefficient := ThinSpectrumSpec.coefficient

private theorem lengths_pos {D M : ℝ} (hD : 0 < D) (hM : 0 < M)
    (j : Fin 2) : 0 < lengths D M j := by
  fin_cases j
  · exact hD
  · exact hM

theorem endpointNull : ThinSpectrumSpec.endpointNull_type := by
  intro D M
  change volume.restrict (univ.pi fun j => Ico 0 (lengths D M j)) = _
  rw [volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  congr 1
  funext j
  exact Measure.restrict_congr_set Ico_ae_eq_Ioc

private def toUnit (D M : ℝ) : Point → Point :=
  fun x j => x j / lengths D M j

private abbrev unitCube := AN06.Fourier.fundamentalCube 1 2 0

private theorem toUnit_measurePreserving {D M : ℝ} (hD : 0 < D) (hM : 0 < M) :
    MeasurePreserving (toUnit D M) (cellArea D M) (volume.restrict unitCube) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun j => (lengths D M j)⁻¹)
  have hA : ⇑(Matrix.toLin' A) = toUnit D M := by
    funext x j
    simp [A, Matrix.toLin'_apply, Matrix.mulVec_diagonal, toUnit, div_eq_inv_mul]
  have hdet : A.det = (D * M)⁻¹ := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    change D⁻¹ * M⁻¹ = (D * M)⁻¹
    rw [mul_inv]
  have hm : Measurable (toUnit D M) := by
    rw [← hA]
    exact (Matrix.toLin' A).continuous_on_pi.measurable
  have hp : toUnit D M ⁻¹' unitCube = univ.pi (fun j => Ioc 0 (lengths D M j)) := by
    ext x
    simp only [unitCube, AN06.Fourier.fundamentalCube,
      AN06.Fourier.TorusNormalizationSpec.fundamentalCube, Pi.zero_apply, zero_add,
      mem_preimage, mem_univ_pi, mem_Ioc, toUnit]
    apply forall_congr'
    intro j
    rw [lt_div_iff₀ (lengths_pos hD hM j), div_le_iff₀ (lengths_pos hD hM j),
      zero_mul, one_mul]
  have hv : Measure.map (toUnit D M) volume = ENNReal.ofReal (D * M) • volume := by
    rw [← hA, Real.map_matrix_volume_pi_eq_smul_volume_pi (by
      rw [hdet]; positivity : A.det ≠ 0), hdet, inv_inv, abs_of_pos (mul_pos hD hM)]
  have hs : MeasurableSet unitCube := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  refine ⟨hm, ?_⟩
  change Measure.map (toUnit D M)
      (ENNReal.ofReal ((D * M)⁻¹) • volume.restrict (cell D M)) = _
  rw [Measure.map_smul _ hm.aemeasurable, endpointNull D M, ← hp,
    ← Measure.restrict_map hm hs, hv,
    Measure.restrict_smul, smul_smul, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (mul_ne_zero hD.ne' hM.ne'), ENNReal.ofReal_one, one_smul]

theorem quotientMeasurePreserving : ThinSpectrumSpec.quotientMeasurePreserving_type := by
  intro D M hD hDM
  have hq := AN06.Fourier.torusQuotient_measurePreserving 1 2 (0 : Point)
  simp only [one_pow, inv_one, ENNReal.ofReal_one, one_smul] at hq
  exact hq.comp (toUnit_measurePreserving hD (hD.trans_le hDM))

/-- The cell coordinates transport normalized complex plane area to normalized cell area. -/
theorem complexCell_measurePreserving (D M : ℝ) :
    MeasurePreserving Complex.measurableEquivPi
      (ENNReal.ofReal ((D * M)⁻¹) •
        planeArea.restrict {z : ℂ | z.re ∈ Ico 0 D ∧ z.im ∈ Ico 0 M})
      (cellArea D M) := by
  have h := Complex.volume_preserving_equiv_pi
  have hs : MeasurableSet (cell D M) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hp : Complex.measurableEquivPi ⁻¹' cell D M =
      {z : ℂ | z.re ∈ Ico 0 D ∧ z.im ∈ Ico 0 M} := by
    ext z
    simp [cell, ThinSpectrumSpec.cell, ThinSpectrumSpec.lengths, Fin.forall_fin_two]
  refine ⟨h.measurable, ?_⟩
  change Measure.map Complex.measurableEquivPi
      (ENNReal.ofReal ((D * M)⁻¹) • volume.restrict _) = _
  rw [Measure.map_smul _ h.measurable.aemeasurable, ← hp, ← Measure.restrict_map h.measurable hs, h.map_eq]
  rfl

/-- Pullbacks along the quotient have both physical periods, including negative shifts. -/
theorem quotient_add_lattice (D M : ℝ) (hD : 0 < D) (hDM : D ≤ M)
    (x : Point) (k : Frequency) :
    quotient D M (fun j => x j + (k j : ℝ) * lengths D M j) = quotient D M x := by
  funext j
  have hL := lengths_pos hD (hD.trans_le hDM) j
  have hk : ((k j : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k j, by simp [zsmul_eq_mul]⟩
  change (((x j + (k j : ℝ) * lengths D M j) / lengths D M j : ℝ) :
    AddCircle (1 : ℝ)) = _
  rw [add_div, mul_div_cancel_right₀ _ hL.ne', AddCircle.coe_add, hk, add_zero]
  rfl

theorem modeFormula : ThinSpectrumSpec.modeFormula_type := by
  intro D M k x
  change AN06.Fourier.mode 1 2 k (fun j => ((toUnit D M x j : ℝ) : AddCircle (1 : ℝ))) = _
  rw [AN06.Fourier.mode_formula, Fin.sum_univ_two]
  simp only [Complex.ofReal_one, div_one]
  rfl

private def representative (D M : ℝ) (t : Torus) : Point :=
  fun j => lengths D M j * (AddCircle.measurableEquivIoc (T := 1) 0 (t j) : ℝ)

private theorem measurable_representative (D M : ℝ) : Measurable (representative D M) := by
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_const_mul _).comp
    (measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIoc (T := 1) 0).measurable.comp (measurable_pi_apply j)))

private theorem representative_ae_leftInverse {D M : ℝ} (hD : 0 < D) (hM : 0 < M) :
    representative D M ∘ quotient D M =ᵐ[cellArea D M] id := by
  change _ =ᵐ[ENNReal.ofReal ((D * M)⁻¹) • volume.restrict (cell D M)] _
  rw [endpointNull D M]
  apply Measure.ae_smul_measure _ _
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Point))
    (MeasurableSet.univ_pi fun j : Fin 2 => measurableSet_Ioc (a := 0)
      (b := lengths D M j))] with x hx
  funext j
  have hL := lengths_pos hD hM j
  have hj : x j ∈ Ioc 0 (lengths D M j) := mem_univ_pi.mp hx j
  let u : Ioc (0 : ℝ) (0 + 1) := ⟨x j / lengths D M j, by
    simp only [zero_add, mem_Ioc]
    exact ⟨div_pos hj.1 hL, (div_le_one hL).mpr hj.2⟩⟩
  have hu := (AddCircle.measurableEquivIoc (T := 1) 0).apply_symm_apply u
  change (AddCircle.measurableEquivIoc (T := 1) 0) ((u : ℝ) : AddCircle (1 : ℝ)) = u at hu
  change lengths D M j * (AddCircle.measurableEquivIoc (T := 1) 0
    ((u : ℝ) : AddCircle (1 : ℝ)) : ℝ) = x j
  rw [hu]
  exact mul_div_cancel₀ _ hL.ne'

private theorem representative_measurePreserving {D M : ℝ} (hD : 0 < D) (hDM : D ≤ M) :
    MeasurePreserving (representative D M) haar (cellArea D M) := by
  have hq := quotientMeasurePreserving D M hD hDM
  have hr := measurable_representative D M
  refine ⟨hr, ?_⟩
  rw [← hq.map_eq, Measure.map_map hr hq.measurable,
    Measure.map_congr (representative_ae_leftInverse hD (hD.trans_le hDM)), Measure.map_id]

theorem periodicLift : ThinSpectrumSpec.periodicLift_type := by
  intro D M hD hDM f
  have hq := quotientMeasurePreserving D M hD hDM
  let hr := representative_measurePreserving hD hDM
  refine ⟨Lp.compMeasurePreserving (representative D M) hr f, ?_⟩
  have hlift := hq.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f hr)
  exact hlift.trans ((representative_ae_leftInverse hD (hD.trans_le hDM)).fun_comp f)

private theorem quotient_representative {D M : ℝ} (hD : 0 < D) (hM : 0 < M) (t : Torus) :
    quotient D M (representative D M t) = t := by
  funext j
  let e := AddCircle.measurableEquivIoc (T := 1) 0
  change (((lengths D M j * (e (t j) : ℝ)) / lengths D M j : ℝ) : AddCircle (1 : ℝ)) = t j
  rw [mul_div_cancel_left₀ _ (lengths_pos hD hM j).ne']
  exact e.symm_apply_apply (t j)

private theorem integral_quotient {D M : ℝ} (hD : 0 < D) (hDM : D ≤ M) (f : Torus → ℂ) :
    (∫ t, f t ∂haar) = ∫ x, f (quotient D M x) ∂cellArea D M := by
  have hq := quotientMeasurePreserving D M hD hDM
  by_cases hf : AEStronglyMeasurable f haar
  · rw [← hq.map_eq] at hf ⊢
    exact integral_map hq.aemeasurable hf
  · rw [integral_non_aestronglyMeasurable hf, integral_non_aestronglyMeasurable]
    intro h
    apply hf
    have hr := representative_measurePreserving hD hDM
    have he : (fun x => f (quotient D M x)) ∘ representative D M = f :=
      funext fun t => congrArg f (quotient_representative hD (hD.trans_le hDM) t)
    rw [← he]
    exact h.comp_quasiMeasurePreserving hr.quasiMeasurePreserving

theorem cellIntegral : ThinSpectrumSpec.cellIntegral_type := by
  intro D M hD hDM f
  rw [integral_quotient hD hDM]
  change (∫ x, f (quotient D M x) ∂ENNReal.ofReal ((D * M)⁻¹) •
    volume.restrict (cell D M)) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_nonneg hD.le (hD.trans_le hDM).le))]

/-- Pull an (L^2) class on the unit torus back to the normalized physical cell. -/
def pullback (D M : ℝ) (hD : 0 < D) (hDM : D ≤ M) : TorusL2 →ₗᵢ[ℂ] CellL2 D M :=
  Lp.compMeasurePreservingₗᵢ ℂ (quotient D M) (quotientMeasurePreserving D M hD hDM)

theorem pullback_surjective (D M : ℝ) (hD : 0 < D) (hDM : D ≤ M) :
    Function.Surjective (pullback D M hD hDM) := by
  intro f
  obtain ⟨g, hg⟩ := periodicLift D M hD hDM f
  refine ⟨g, Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving g _).trans hg

theorem pullback_coefficient (D M : ℝ) (hD : 0 < D) (hDM : D ≤ M)
    (g : TorusL2) (k : Frequency) :
    coefficient D M (pullback D M hD hDM g) k = AN06.Fourier.coefficient 1 2 g k := by
  change (∫ x, pullback D M hD hDM g x * mode D M (-k) x ∂cellArea D M) =
    ∫ t, g t * AN06.Fourier.mode 1 2 (-k) t ∂haar
  rw [integral_quotient hD hDM (fun t => g t * AN06.Fourier.mode 1 2 (-k) t)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving g (quotientMeasurePreserving D M hD hDM)]
    with x hx
  change pullback D M hD hDM g x = g (quotient D M x) at hx
  rw [hx, modeFormula D M]

theorem expansion : ThinSpectrumSpec.expansion_type := by
  intro D M hD hDM
  let P := pullback D M hD hDM
  refine ⟨fun k => P (AN06.Fourier.modeL2 1 2 k), ?_, ?_⟩
  · intro k
    have hq := quotientMeasurePreserving D M hD hDM
    have hmode := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) haar (AN06.Fourier.mode 1 2 k)
    exact (Lp.coeFn_compMeasurePreserving (AN06.Fourier.modeL2 1 2 k) hq).trans
      ((hq.quasiMeasurePreserving.ae_eq_comp hmode).trans
        (Filter.Eventually.of_forall (modeFormula D M k)))
  · intro f
    obtain ⟨g, rfl⟩ := pullback_surjective D M hD hDM f
    simpa only [Function.comp_def, LinearIsometry.coe_toLinearMap, map_smul,
      pullback_coefficient] using
      (AN06.Fourier.hasSum_torusFourierSeries 1 2 g).map P.toLinearMap P.continuous

theorem parseval : ThinSpectrumSpec.parseval_type := by
  intro D M hD hDM f
  obtain ⟨g, rfl⟩ := pullback_surjective D M hD hDM f
  simpa only [pullback_coefficient, LinearIsometry.norm_map] using
    AN06.Fourier.hasSum_sq_torusFourierCoefficient 1 2 g

end YeChenII.ThinSpectrum
