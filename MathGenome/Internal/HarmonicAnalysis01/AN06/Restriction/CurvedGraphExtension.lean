import MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.CurvedPhaseData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.CurvedGraphExtension
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.GraphAdjoint
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.FunctionSpaces.ScalarLpDuality
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

import MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.GraphAdjoint
open MeasureTheory Filter
open scoped ENNReal

namespace AN06.Restriction.CurvedGraphExtension

open Specs.AN06.Fourier Specs.AN06.Oscillation Specs.AN06.Restriction.GraphAdjoint
  Specs.AN06.Restriction.GraphDispersion Specs.AN06.Restriction.CurvedGraphExtension

noncomputable section

variable {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ}

private theorem graphExponents_conjugate (hd : 0 < d) :
    ENNReal.HolderConjugate (graphInputExponent d) (graphOutputExponent d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [ENNReal.holderConjugate_iff, graphInputExponent, graphOutputExponent,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
  congr 1
  field_simp
  ring

private theorem integral_mul_norm_le_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have htwo : ENNReal.ofReal 2 = 2 := by norm_num
  have hf' : MemLp f (ENNReal.ofReal 2) μ := htwo ▸ hf
  have hg' : MemLp g (ENNReal.ofReal 2) μ := htwo ▸ hg
  rw [toReal_eLpNorm, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  simpa [one_div] using
    integral_mul_norm_le_Lp_mul_Lq (Real.HolderConjugate.two_two) hf' hg'

private theorem graphExtension_pointwise (hU : IsOpen U) (hχ : SmoothCompactAmplitude U χ)
    (h : PatchL2 U) (z : Spacetime d) :
    ‖graphExtension U φ χ h z‖ ≤ (eLpNorm χ 2 (volume.restrict U)).toReal * ‖h‖ := by
  have hχ₂ : MemLp χ 2 (volume.restrict U) :=
    (AN06.Oscillation.smoothCompactAmplitude_contDiff hU hχ).continuous.memLp_of_hasCompactSupport
      hχ.2.1
  rw [graphExtension]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [graphIntegrand, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    ← Lp.norm_def] using integral_mul_norm_le_L2 hχ₂ (Lp.memLp h)

/-- The bilinear functional uses the conjugate of the graph integral as its density. -/
private def schwartzPairing (E : Spacetime d → ℂ)
    (hE : ∀ F : SchwartzMap (Spacetime d) ℂ,
      Integrable (fun z => F z * star (E z)) (spacetimeVolume d)) :
    SchwartzMap (Spacetime d) ℂ →ₗ[ℂ] ℂ where
  toFun F := ∫ z, F z * star (E z) ∂spacetimeVolume d
  map_add' F G := by
    simpa only [add_apply, add_mul] using integral_add (hE F) (hE G)
  map_smul' c F := by
    simp only [smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact integral_const_mul _ _

private theorem endpoint_from_pairing (adjointMem : adjointMemLpType)
    (pairing : extensionPairingType) (hφ : CurvedPhase U φ) (hχ : SmoothCompactAmplitude U χ)
    {A : ℝ} (hA : 0 ≤ A)
    (bound : ∀ F : SchwartzMap (Spacetime d) ℂ,
      (eLpNorm (graphAdjoint φ χ F) 2 (volume.restrict U)).toReal ≤
        A * (eLpNorm F (graphInputExponent d) (spacetimeVolume d)).toReal)
    (h : PatchL2 U) :
    MemLp (graphExtension U φ χ h) (graphOutputExponent d) (spacetimeVolume d) ∧
    (eLpNorm (graphExtension U φ χ h) (graphOutputExponent d) (spacetimeVolume d)).toReal ≤
      A * ‖h‖ := by
  let μ := spacetimeVolume d
  let p := graphInputExponent d
  let q := graphOutputExponent d
  let : ENNReal.HolderConjugate p q := graphExponents_conjugate hφ.1
  let : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hp : p ≠ ∞ := ENNReal.ofReal_ne_top
  let : μ.IsAddHaarMeasure := by
    let e : Euclidean (d + 1) ≃L[ℝ] (ℝ × Euclidean d) := spacetimeCoordinates d
    have he : (volume : Measure (Euclidean (d + 1))).map e = μ :=
      (AN06.Oscillation.spacetimeCoordinates_measurePreserving d).map_eq
    exact he ▸ e.isAddHaarMeasure_map volume
  let : μ.HasTemperateGrowth := inferInstance
  let : SigmaFinite μ := by
    change SigmaFinite (volume : Measure (ℝ × Euclidean d))
    infer_instance
  let E := graphExtension U φ χ h
  have hE : Continuous E :=
    AN06.Oscillation.graphExtension_continuous hφ.2.1 hφ.2.2.2.1.continuousOn hχ h
  have hpairIntegrable (F : SchwartzMap (Spacetime d) ℂ) :
      Integrable (fun z => F z * star (E z)) μ := by
    have hi := Complex.conjCLE.toContinuousLinearMap.integrable_comp (pairing hφ hχ F h).1
    change Integrable (fun z => star (E z * star (F z))) μ at hi
    simpa only [star_mul, star_star] using hi
  let I := schwartzPairing E hpairIntegrable
  let j := (SchwartzMap.toLpCLM ℂ ℂ p μ).toLinearMap
  have hj : DenseRange j := SchwartzMap.denseRange_toLpCLM (F := ℂ) hp
  have htest (F : SchwartzMap (Spacetime d) ℂ) :
      ‖I F‖ ≤ (A * ‖h‖) * ‖j F‖ := by
    let G := graphAdjoint φ χ F
    have hG : MemLp G 2 (volume.restrict U) := (adjointMem hφ hχ F).2
    have hstar : I F = star (∫ z, E z * star (F z) ∂μ) := by
      change (∫ z, F z * star (E z) ∂μ) = _
      calc
        _ = ∫ z, star (E z * star (F z)) ∂μ := by simp only [star_mul, star_star]
        _ = _ := integral_conj
    rw [hstar, norm_star, (pairing hφ hχ F h).2.2]
    calc
      ‖∫ x in U, h x * star (G x)‖ ≤ ∫ x in U, ‖h x‖ * ‖G x‖ := by
        simpa only [norm_mul, norm_star] using
          (norm_integral_le_integral_norm (μ := volume.restrict U)
            (fun x => h x * star (G x)))
      _ ≤ (eLpNorm (⇑h) 2 (volume.restrict U)).toReal *
          (eLpNorm G 2 (volume.restrict U)).toReal :=
        integral_mul_norm_le_L2 (Lp.memLp h) hG
      _ ≤ ‖h‖ * (A * ‖j F‖) := by
        rw [← Lp.norm_def]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [j, ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply,
            SchwartzMap.norm_toLp] using bound F) (norm_nonneg h)
      _ = (A * ‖h‖) * ‖j F‖ := by ring
  let L := I.extendOfNorm j
  have hL (F : SchwartzMap (Spacetime d) ℂ) : L (j F) = I F :=
    LinearMap.extendOfNorm_eq hj ⟨_, htest⟩ F
  have hLnorm : ‖L‖ ≤ A * ‖h‖ :=
    LinearMap.opNorm_extendOfNorm_le hj (mul_nonneg hA (norm_nonneg _)) htest
  obtain ⟨g, ⟨hg, hgnorm⟩, _⟩ :=
    ExpandedFA.FunctionSpaces.lp_duality_sigmaFinite μ p q hp L
  have hconj : (fun z => star (E z)) =ᵐ[μ] (g : Spacetime d → ℂ) := by
    apply ae_eq_of_integral_contDiff_smul_eq hE.star.locallyIntegrable
      ((Lp.memLp g).locallyIntegrable (ENNReal.HolderConjugate.one_le q p))
    intro u hu huc
    let F := (huc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hu)
    have hF : ∀ z, F z = (u z : ℂ) := fun _ => rfl
    have hcoe : (j F : Spacetime d → ℂ) =ᵐ[μ] F := F.coeFn_toLp p μ
    calc
      (∫ z, u z • star (E z) ∂μ) = I F := by
        change _ = ∫ z, F z * star (E z) ∂μ
        simp only [hF, Complex.real_smul]
      _ = L (j F) := (hL F).symm
      _ = ∫ z, (j F) z * g z ∂μ := (hg (j F)).2
      _ = ∫ z, u z • g z ∂μ := by
        apply integral_congr_ae
        filter_upwards [hcoe] with z hz
        rw [hz, hF, Complex.real_smul]
  have hae : E =ᵐ[μ] (star (g : Spacetime d → ℂ)) := by
    filter_upwards [hconj] with z hz
    exact (star_star (E z)).symm.trans (congrArg star hz)
  refine ⟨(Lp.memLp g).star.ae_eq hae.symm, ?_⟩
  rw [eLpNorm_congr_ae hae, eLpNorm_star, ← Lp.norm_def, hgnorm]
  exact hLnorm

private theorem eLpNorm_le_of_pointwise_and_endpoint {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} {q r B : ℝ≥0∞} (hq : q ≠ 0) (hqt : q ≠ ∞)
    (hqr : q ≤ r) (hf : AEStronglyMeasurable f μ)
    (hpoint : ∀ x, ‖f x‖ₑ ≤ B) (hbound : eLpNorm f q μ ≤ B) :
    eLpNorm f r μ ≤ B := by
  by_cases hrt : r = ∞
  · subst r
    rw [eLpNorm_exponent_top hf]
    exact eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall hpoint)
  have hr : r ≠ 0 := (pos_of_ne_zero hq |>.trans_le hqr).ne'
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq hqt
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr hrt
  have hqr' : q.toReal ≤ r.toReal := ENNReal.toReal_mono hrt hqr
  have hqint : (∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂μ) ≤ B ^ q.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq hqt hf] at hbound
    have hpow := ENNReal.rpow_le_rpow hbound hqpos.le
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hqpos.ne', ENNReal.rpow_one] at hpow
  have hexp : q.toReal + (r.toReal - q.toReal) = r.toReal := by ring
  have hdiff : 0 ≤ r.toReal - q.toReal := sub_nonneg.mpr hqr'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr hrt hf]
  calc
    (∫⁻ x, ‖f x‖ₑ ^ r.toReal ∂μ) ^ (1 / r.toReal) ≤
        (B ^ (r.toReal - q.toReal) * ∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂μ) ^ (1 / r.toReal) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      rw [← lintegral_const_mul'' _ (hf.enorm.pow_const _)]
      apply lintegral_mono
      intro z
      calc
        ‖f z‖ₑ ^ r.toReal = ‖f z‖ₑ ^ (r.toReal - q.toReal) * ‖f z‖ₑ ^ q.toReal := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hdiff hqpos.le]
          congr 1
          ring
        _ ≤ B ^ (r.toReal - q.toReal) * ‖f z‖ₑ ^ q.toReal :=
          mul_le_mul' (ENNReal.rpow_le_rpow (hpoint z) hdiff) le_rfl
    _ ≤ (B ^ (r.toReal - q.toReal) * B ^ q.toReal) ^ (1 / r.toReal) :=
      ENNReal.rpow_le_rpow (by gcongr) (by positivity)
    _ = B := by
      rw [mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ hqpos.le hdiff, hexp,
        ← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hrpos.ne', ENNReal.rpow_one]

theorem extension_bound_conditional (adjointMem : adjointMemLpType)
    (pairing : extensionPairingType) (adjointBound : adjointBoundType) :
    extensionBoundType := by
  intro d U φ χ hφ hχ
  obtain ⟨A, hA, hbound⟩ := adjointBound hφ hχ
  let B := (eLpNorm χ 2 (volume.restrict U)).toReal
  let C := max A B
  refine ⟨C, hA.trans_le (le_max_left _ _), ?_⟩
  intro r hr h
  obtain ⟨hend, hendBound⟩ := endpoint_from_pairing adjointMem pairing hφ hχ hA.le hbound h
  have hC : 0 ≤ C * ‖h‖ := mul_nonneg (hA.le.trans (le_max_left _ _)) (norm_nonneg _)
  have hq : graphOutputExponent d ≠ 0 := by
    let := graphExponents_conjugate hφ.1
    exact ENNReal.HolderConjugate.ne_zero (graphOutputExponent d) (graphInputExponent d)
  have hnorm : eLpNorm (graphExtension U φ χ h) r (spacetimeVolume d) ≤
      ENNReal.ofReal (C * ‖h‖) := by
    apply eLpNorm_le_of_pointwise_and_endpoint hq ENNReal.ofReal_ne_top hr
      hend.aestronglyMeasurable
    · intro z
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hC]
      exact (graphExtension_pointwise hφ.2.1 hχ h z).trans
        (mul_le_mul_of_nonneg_right (le_max_right A B) (norm_nonneg _))
    · rw [← ENNReal.ofReal_toReal hend.eLpNorm_ne_top, ENNReal.ofReal_le_ofReal_iff hC]
      exact hendBound.trans (mul_le_mul_of_nonneg_right (le_max_left A B) (norm_nonneg _))
  exact ⟨hnorm.trans_lt ENNReal.ofReal_lt_top,
    ENNReal.toReal_le_of_le_ofReal hC hnorm⟩

end

end AN06.Restriction.CurvedGraphExtension

theorem _root_.«AN06».«Restriction».«CurvedGraphExtension».«extension_bound» : _root_.«Specs».«AN06».«Restriction».«CurvedGraphExtension».«extensionBoundType» :=
  @_root_.«AN06».«Restriction».«CurvedGraphExtension».«extension_bound_conditional» (@_root_.«AN06».«Restriction».«GraphAdjoint».«adjoint_memLp») (@_root_.«AN06».«Restriction».«GraphAdjoint».«extension_pairing») (@_root_.«AN06».«Restriction».«GraphAdjoint».«adjoint_bound»)
