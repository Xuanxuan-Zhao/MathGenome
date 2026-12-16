import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcInjection
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.BinaryConcavity
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcConcavity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory Set
open scoped ENNReal

namespace ShiftLimits

noncomputable section

open private measurableSet_translatedArc measurable_arcProbability_fixed
  arcProbability_mem_Icc haar_isHaar from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity
open private integrable_comp_of_ae_unitInterval integrable_sq_sub_of_ae_unitInterval
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.BinaryConcavity

local notation "haar" => (circleHaar : Measure Circle)

private theorem arcProbability_barycentre {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    (hα : IsArcLength α) (P : ProbabilityMeasure Ω) (Λ : Ω → ProbabilityMeasure Circle)
    (hΛ : AEMeasurable Λ (P : Measure Ω)) (u : Circle) :
    arcProbability α (barycentre P Λ hΛ) u =
      ∫ ω, arcProbability α (Λ ω) u ∂(P : Measure Ω) := by
  have hs := measurableSet_translatedArc hα u
  have hm : AEMeasurable (fun ω => (Λ ω : Measure Circle) (translatedArc α u)) (P : Measure Ω) :=
    ((Measure.measurable_coe hs).comp measurable_subtype_coe).comp_aemeasurable hΛ
  change ((barycentre P Λ hΛ : Measure Circle) (translatedArc α u)).toReal = _
  rw [barycentre_apply P Λ hΛ hs]
  exact (integral_toReal hm (Filter.Eventually.of_forall fun ω =>
    measure_lt_top (Λ ω : Measure Circle) _)).symm

section RandomLaw

variable {Ω : Type*} [MeasurableSpace Ω]
  {α : ℝ} (hα : IsArcLength α) (P : ProbabilityMeasure Ω)
  (Λ : Ω → ProbabilityMeasure Circle) (hΛ : AEMeasurable Λ (P : Measure Ω))

include hα hΛ in
private theorem aeMeasurable_arcProbability_random :
    AEMeasurable (fun p : Circle × Ω => arcProbability α (Λ p.2) p.1)
      ((haar).prod (P : Measure Ω)) :=
  (measurable_arc_probability α hα).comp_aemeasurable
    (measurable_fst.aemeasurable.prodMk hΛ.comp_snd)

include hα hΛ in
private theorem integrable_arcEntropy_random :
    Integrable (fun p : Circle × Ω => binaryEntropy (arcProbability α (Λ p.2) p.1))
      ((haar).prod (P : Measure Ω)) :=
  integrable_comp_of_ae_unitInterval (aeMeasurable_arcProbability_random hα P Λ hΛ)
    (Filter.Eventually.of_forall fun p => arcProbability_mem_Icc α (Λ p.2) p.1)
    continuous_binaryEntropy

include hα hΛ in
private theorem integrable_arcProbability_sqSub (ρ : ProbabilityMeasure Circle) :
    Integrable (fun p : Circle × Ω =>
      (arcProbability α (Λ p.2) p.1 - arcProbability α ρ p.1)^2)
      ((haar).prod (P : Measure Ω)) :=
  integrable_sq_sub_of_ae_unitInterval (aeMeasurable_arcProbability_random hα P Λ hΛ)
    ((measurable_arcProbability_fixed hα ρ).comp measurable_fst).aemeasurable
    (Filter.Eventually.of_forall fun p => arcProbability_mem_Icc α (Λ p.2) p.1)
    (Filter.Eventually.of_forall fun p => arcProbability_mem_Icc α ρ p.1)

private theorem arcDistance_sq (α : ℝ) (μ ρ : ProbabilityMeasure Circle) :
    arcDistance α μ ρ ^ 2 =
      ∫ u, (arcProbability α μ u - arcProbability α ρ u)^2 ∂haar :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem arcEntropy_barycentre_gap : ArcConcavitySpec.arcEntropyBarycentreGapStatement := by
  intro Ω _ α hα P Λ hΛ
  let ρ := barycentre P Λ hΛ
  let k : ℝ := 2 / Real.log 2
  let D : Circle → Ω → ℝ := fun u ω =>
    (arcProbability α (Λ ω) u - arcProbability α ρ u)^2
  let H : Circle → Ω → ℝ := fun u ω => binaryEntropy (arcProbability α (Λ ω) u)
  have hD : Integrable (Function.uncurry D) ((haar).prod (P : Measure Ω)) :=
    integrable_arcProbability_sqSub hα P Λ hΛ ρ
  have hH : Integrable (Function.uncurry H) ((haar).prod (P : Measure Ω)) :=
    integrable_arcEntropy_random hα P Λ hΛ
  have hρ : Integrable (fun u => binaryEntropy (arcProbability α ρ u)) haar :=
    integrable_comp_of_ae_unitInterval (measurable_arcProbability_fixed hα ρ).aemeasurable
      (Filter.Eventually.of_forall fun u => arcProbability_mem_Icc α ρ u)
      continuous_binaryEntropy
  have hpoint (u : Circle) :
      k * (∫ ω, D u ω ∂(P : Measure Ω)) ≤
        binaryEntropy (arcProbability α ρ u) - ∫ ω, H u ω ∂(P : Measure Ω) := by
    have hm : AEMeasurable (fun ω => arcProbability α (Λ ω) u) (P : Measure Ω) :=
      ((measurable_arc_probability α hα).comp
        (measurable_const.prodMk measurable_id)).comp_aemeasurable hΛ
    have hb := binaryEntropy_integral_gap (P : Measure Ω) hm
      (Filter.Eventually.of_forall fun ω => arcProbability_mem_Icc α (Λ ω) u)
    rw [← arcProbability_barycentre hα P Λ hΛ u] at hb
    exact hb
  have h := integral_mono (hD.integral_prod_left.const_mul k)
    (hρ.sub hH.integral_prod_left) hpoint
  change (∫ u, k * (∫ ω, D u ω ∂(P : Measure Ω)) ∂haar) ≤
    (∫ u, binaryEntropy (arcProbability α ρ u) - (∫ ω, H u ω ∂(P : Measure Ω)) ∂haar) at h
  have hsub :
      (∫ u, binaryEntropy (arcProbability α ρ u) - (∫ ω, H u ω ∂(P : Measure Ω)) ∂haar) =
        arcEntropy α ρ - ∫ u, (∫ ω, H u ω ∂(P : Measure Ω)) ∂haar :=
    integral_sub hρ hH.integral_prod_left
  rw [integral_const_mul, hsub, integral_integral_swap hD, integral_integral_swap hH] at h
  change k * (∫ ω, arcDistance α (Λ ω) ρ ^ 2 ∂(P : Measure Ω)) ≤
    arcEntropy α ρ - ∫ ω, arcEntropy α (Λ ω) ∂(P : Measure Ω)
  simp only [arcDistance_sq]
  exact h

theorem arcEntropy_barycentre_eq_iff : ArcConcavitySpec.arcEntropyBarycentreEqualityStatement := by
  intro Ω _ α hα P Λ hΛ
  let ρ := barycentre P Λ hΛ
  change (arcEntropy α ρ = ∫ ω, arcEntropy α (Λ ω) ∂(P : Measure Ω)) ↔
    Λ =ᵐ[(P : Measure Ω)] fun _ => ρ
  constructor
  · intro heq
    have h := arcEntropy_barycentre_gap α hα P Λ hΛ
    change (2 / Real.log 2) * (∫ ω, arcDistance α (Λ ω) ρ ^ 2 ∂(P : Measure Ω)) ≤
      arcEntropy α ρ - ∫ ω, arcEntropy α (Λ ω) ∂(P : Measure Ω) at h
    rw [heq, sub_self] at h
    have hpos : 0 < 2 / Real.log 2 := div_pos (by norm_num) (Real.log_pos (by norm_num))
    have hn : ∀ᵐ ω ∂(P : Measure Ω), 0 ≤ arcDistance α (Λ ω) ρ ^ 2 :=
      Filter.Eventually.of_forall fun ω => sq_nonneg _
    have hzero : (∫ ω, arcDistance α (Λ ω) ρ ^ 2 ∂(P : Measure Ω)) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h hpos) (integral_nonneg_of_ae hn)
    have hi : Integrable (fun ω => arcDistance α (Λ ω) ρ ^ 2) (P : Measure Ω) := by
      simpa only [arcDistance_sq] using
        (integrable_arcProbability_sqSub hα P Λ hΛ ρ).integral_prod_right
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).mp hzero] with ω hw
    exact ((arcDistance_metric α hα).2.1 _ _).mp (by simpa using hw)
  · intro h
    have he : (fun ω => arcEntropy α (Λ ω)) =ᵐ[(P : Measure Ω)] fun _ => arcEntropy α ρ :=
      h.mono fun ω hw => congrArg (arcEntropy α) hw
    rw [integral_congr_ae he, integral_const]
    simp

end RandomLaw

theorem arcEntropy_finiteMixture_gap : ArcConcavitySpec.arcEntropyFiniteMixtureGapStatement := by
  intro ι _ _ _ α hα P Λ hΛ
  let ρ := barycentre P Λ hΛ
  refine ⟨?_, ?_⟩
  · ext s hs
    rw [barycentre_apply P Λ hΛ hs, lintegral_fintype, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, mul_comm]
  · have h := arcEntropy_barycentre_gap α hα P Λ hΛ
    have hD : Integrable (fun i => arcDistance α (Λ i) ρ ^ 2) (P : Measure ι) := by
      simpa only [arcDistance_sq] using
        (integrable_arcProbability_sqSub hα P Λ hΛ ρ).integral_prod_right
    have hF : Integrable (fun i => arcEntropy α (Λ i)) (P : Measure ι) :=
      (integrable_arcEntropy_random hα P Λ hΛ).integral_prod_right
    simpa [ρ, integral_fintype hD, integral_fintype hF, smul_eq_mul] using h

theorem measurable_rotateLaw : ArcConcavitySpec.measurableRotateLawStatement := by
  intro μ
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have h (v : Circle) :
      (rotateLaw v μ : Measure Circle) s = (μ : Measure Circle) ((fun z => v * z) ⁻¹' s) :=
    μ.map_apply' (measurable_const.mul measurable_id).aemeasurable hs
  change Measurable (fun v => (rotateLaw v μ : Measure Circle) s)
  simp_rw [h]
  exact measurable_measure_prodMk_left (hs.preimage (measurable_fst.mul measurable_snd))

theorem arcEntropy_rotationMixture_gap :
    ArcConcavitySpec.arcEntropyRotationMixtureGapStatement := by
  intro α hα P μ h
  simpa only [arc_entropy_rotate α hα, integral_const, probReal_univ, one_smul] using
    arcEntropy_barycentre_gap α hα P (fun v => rotateLaw v μ) h

theorem arcEntropy_rotationMixture_eq_iff :
    ArcConcavitySpec.arcEntropyRotationMixtureEqualityStatement := by
  intro α hα P μ h
  simpa only [arc_entropy_rotate α hα, integral_const, probReal_univ, one_smul] using
    arcEntropy_barycentre_eq_iff α hα P (fun v => rotateLaw v μ) h

theorem arcEntropy_strictConcave : ArcConcavitySpec.arcEntropyStrictConcavityStatement := by
  intro α hα μ ν ρ hne t ht ht' hρ
  have htc : 0 < 1 - t := sub_pos.mpr ht'
  let P : ProbabilityMeasure Bool :=
    ⟨ENNReal.ofReal t • Measure.dirac true + ENNReal.ofReal (1 - t) • Measure.dirac false,
      ⟨by
        simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
          smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add ht.le htc.le]
        simp⟩⟩
  let Λ : Bool → ProbabilityMeasure Circle := fun b => if b then μ else ν
  have hm : Measurable Λ := measurable_of_countable Λ
  have htrue : (P : Measure Bool) {true} = ENNReal.ofReal t := by
    simp [P, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply']
  have hfalse : (P : Measure Bool) {false} = ENNReal.ofReal (1 - t) := by
    simp [P, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply']
  obtain ⟨hb, hg⟩ := arcEntropy_finiteMixture_gap α hα P Λ hm.aemeasurable
  have heq : ArcSpec.barycentre P Λ hm.aemeasurable = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hρ]
    simpa [Fintype.sum_bool, Λ, htrue, hfalse, add_comm] using hb
  rw [heq] at hg
  simp only [Fintype.sum_bool, Λ, Bool.false_eq_true, ite_false, ite_true, measureReal_def,
    htrue, hfalse, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal htc.le] at hg
  have hmetric := (arcDistance_metric α hα).2.1
  have hpos : 0 < t * arcDistance α μ ρ ^ 2 + (1 - t) * arcDistance α ν ρ ^ 2 := by
    by_cases h : μ = ρ
    · have hn : arcDistance α ν ρ ≠ 0 := fun hd => hne (h.trans ((hmetric _ _).mp hd).symm)
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le (sq_nonneg _))
        (mul_pos htc (sq_pos_of_ne_zero hn))
    · exact add_pos_of_pos_of_nonneg
        (mul_pos ht (sq_pos_of_ne_zero (fun hd => h ((hmetric _ _).mp hd))))
        (mul_nonneg htc.le (sq_nonneg _))
  have hk : 0 < 2 / Real.log 2 := div_pos (by norm_num) (Real.log_pos (by norm_num))
  linarith [lt_of_lt_of_le (mul_pos hk hpos) hg]

private theorem rotateLaw_haar (v : Circle) : rotateLaw v circleHaar = circleHaar := by
  apply ProbabilityMeasure.toMeasure_injective
  change (haar).map (fun z => v * z) = haar
  exact (measurePreserving_mul_left haar v).map_eq

theorem barycentre_haar_rotations : ArcConcavitySpec.barycentreHaarRotationsStatement := by
  intro μ h
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  change (barycentre circleHaar (fun v => rotateLaw v μ) h : Measure Circle) s = haar s
  rw [barycentre_apply circleHaar _ h hs]
  let f : Circle → Circle → ℝ≥0∞ := fun v z => s.indicator 1 (v * z)
  have hf : Measurable (Function.uncurry f) :=
    (measurable_const.indicator hs).comp (measurable_fst.mul measurable_snd)
  have hleft (v : Circle) :
      (rotateLaw v μ : Measure Circle) s = ∫⁻ z, f v z ∂(μ : Measure Circle) := by
    change (μ.map (fun z => v * z) : Measure Circle) s = _
    rw [μ.map_apply' (f := fun z => v * z) (measurable_const.mul measurable_id).aemeasurable hs]
    exact (lintegral_indicator_one (s := (fun z : Circle => v * z) ⁻¹' s)
      (hs.preimage (measurable_const.mul measurable_id))).symm
  have hright (z : Circle) : (∫⁻ v, f v z ∂haar) = haar s := by
    change (∫⁻ v, s.indicator 1 (v * z) ∂haar) = _
    simp_rw [mul_comm _ z]
    exact ((measurePreserving_mul_left haar z).lintegral_comp
      (f := s.indicator (1 : Circle → ℝ≥0∞)) (measurable_const.indicator hs)).trans
      (lintegral_indicator_one hs)
  simp_rw [hleft]
  rw [lintegral_lintegral_swap hf.aemeasurable]
  simp [hright]

theorem arcEntropy_haar_rotation_gap : ArcConcavitySpec.arcEntropyHaarRotationGapStatement := by
  intro α hα μ
  have hm := (measurable_rotateLaw μ).aemeasurable (μ := haar)
  have h := arcEntropy_rotationMixture_gap α hα circleHaar μ hm
  dsimp only at h
  rw [barycentre_haar_rotations μ hm] at h
  have hdist (v : Circle) : arcDistance α (rotateLaw v μ) circleHaar =
      arcDistance α μ circleHaar := by
    simpa only [rotateLaw_haar] using arcDistance_rotate α hα v μ circleHaar
  simpa only [hdist, integral_const, probReal_univ, one_smul] using h

theorem arcEntropy_haar_rotation_eq_iff :
    ArcConcavitySpec.arcEntropyHaarRotationEqualityStatement := by
  intro α hα μ
  constructor
  · intro heq
    have h := arcEntropy_haar_rotation_gap α hα μ
    rw [heq, sub_self] at h
    have hk : 0 < 2 / Real.log 2 := div_pos (by norm_num) (Real.log_pos (by norm_num))
    have hz := le_antisymm (nonpos_of_mul_nonpos_right h hk) (sq_nonneg _)
    exact ((arcDistance_metric α hα).2.1 _ _).mp (by simpa using hz)
  · rintro rfl
    rfl

end

end ShiftLimits
