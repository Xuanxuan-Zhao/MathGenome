import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralReach
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralExpansion
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpReach
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SpectralExpansion
open Filter LocalUniformity
open LocalUniformity.SpScaleSpec LocalUniformity.SpRecordsSpec LocalUniformity.SpExpandSpec

namespace OrdinaryV89.SpectralReach

open private logarithmic_layers layerConstant layerConstant_pos scale_pos
  envelope_mono envelope_pos envelope_one_le envelope_step inv_bound spectral_log_bound
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpReach

/-- Specialize the reachability argument to the adopted paper's graph exponent. -/
theorem reach_conditional.{a,u,v,w,z}
    (expansion : SpectralExpansionSpec.expansionStatement.{a,u,v,w,z}) :
    SpectralReachSpec.reachStatement.{a,u,v,w,z} := by
  refine ⟨layerConstant, layerConstant_pos, ?_⟩
  intro D k hD hk
  obtain ⟨bg, hbg, hgraphs⟩ := expansion D k hD hk
  refine ⟨bg, hbg, ?_⟩
  intro ι l X bStar B hX hb hB H k' d M hd C V E instV instE G hY hh hT Q hQ hJ
  obtain ⟨_, _, Cmix, hCmix, hmix, hsets⟩ :=
    hgraphs l X bStar B hX hb hB hd C G hY hh hT Q hQ hJ
  refine ⟨Cmix, hCmix, hmix, ?_⟩
  intro K d₀ hv
  obtain ⟨cStar, dStar, hcStar, hdStar, hmax⟩ := hsets K d₀ hv
  refine ⟨cStar, dStar, hcStar, hdStar, ?_⟩
  intro c₀ Q₀ hQ₀ hseed
  obtain ⟨Qm, hQm, hmixBound⟩ := hCmix
  obtain ⟨Qs, hQs, hsizeBound⟩ := hcStar
  obtain ⟨Qd, hQd, hdensityBound⟩ := hdStar
  -- A single envelope bounds the mixing constant and all the reciprocal proportions.
  let q := Q + Q₀ + Qm + Qs + Qd
  have hq : 0 < q := by dsimp [q]; positivity
  -- Each increment absorbs fixed constants and the square of the preceding envelope.
  let Qt := q + 1
  let Q₁ := Qt + 1
  have hQt : 0 < Qt := by dsimp [Qt]; positivity
  have hQ₁ : 0 < Q₁ := by dsimp [Q₁]; positivity
  refine ⟨fun i => (spectralEnvelope Qt (X i))⁻¹,
    fun i => (spectralEnvelope Q₁ (X i))⁻¹, Qt, Q₁, Q₁ + 1,
    hQt, hQ₁, by positivity, ?_⟩
  let K' := max 1 K
  have hK' : 1 ≤ K' := le_max_left ..
  have htend : Tendsto (fun i => tStar (X i)) l atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hX))
  filter_upwards [hv, hmix, hseed, hmixBound, hsizeBound, hdensityBound, hmax Q₁ hQ₁,
    htend.eventually_ge_atTop 1,
    htend.eventually_ge_atTop (3 + Real.log (8 * K')),
    htend.eventually_ge_atTop (3 + Real.log 2),
    htend.eventually_ge_atTop (layerConstant * (2 + Real.log (2 * K')))]
    with i hiV hiMix hiSeed hiCM hiSize hiDensity hiMax ht htMix htCut htLayer
  obtain ⟨hcS, hdS, hchoose⟩ := hiMax
  have hN := scale_pos (G i)
  have hmixPos := hiMix.1
  let e := spectralEnvelope q (X i)
  let f := spectralEnvelope Qt (X i)
  let g := spectralEnvelope Q₁ (X i)
  have he : 0 < e := envelope_pos ..
  have hf : 0 < f := envelope_pos ..
  have hg : 0 < g := envelope_pos ..
  have hCM : Cmix i ≤ e := (le_abs_self _).trans
    (hiCM.trans (envelope_mono ht (by dsimp [q]; linarith)))
  have hsize : e⁻¹ ≤ cStar i :=
    inv_bound he hcS (hiSize.trans (envelope_mono ht (by dsimp [q]; linarith)))
  have hdensity : e⁻¹ ≤ dStar i :=
    inv_bound he hdS (hiDensity.trans (envelope_mono ht (by dsimp [q]; linarith)))
  have hseedBound : e⁻¹ ≤ c₀ i :=
    (inv_anti₀ (envelope_pos Q₀ (X i)) (envelope_mono ht (by dsimp [q]; linarith))).trans hiSeed
  have hfInv : f⁻¹ ≤ e⁻¹ :=
    inv_anti₀ he (envelope_mono ht (by dsimp [Qt]; linarith))
  have hfLarge : 1 ≤ f := envelope_one_le ht
  have hcutScale : 2 * f ^ 2 < g := envelope_step hQt.le (by norm_num) htCut
  have hcutBound : g⁻¹ < min (cStar i * min (c₀ i) f⁻¹ / 2)
      ((Fintype.card (V i) : ℝ) / graphScale (G i)) := by
    have hcutInv : g⁻¹ < (2 * f ^ 2)⁻¹ := inv_strictAnti₀ (by positivity) hcutScale
    apply lt_min
    · refine hcutInv.trans_le ?_
      rw [show (2 * f ^ 2)⁻¹ = f⁻¹ * f⁻¹ / 2 by field_simp]
      gcongr
      · exact hfInv.trans hsize
      · exact le_min (hfInv.trans hseedBound) le_rfl
    · have hvertex : (spectralEnvelope Q (X i))⁻¹ ≤
          (Fintype.card (V i) : ℝ) / graphScale (G i) := by
        apply (le_div_iff₀ hN).mpr
        simpa [div_eq_mul_inv, mul_comm] using hiV.1
      have hfSquare : f ≤ 2 * f ^ 2 := by
        nlinarith only [mul_nonneg hf.le (sub_nonneg.mpr hfLarge), hf.le]
      exact hcutInv.trans_le ((inv_anti₀ hf hfSquare).trans
        (hfInv.trans ((inv_anti₀ (envelope_pos Q (X i))
          (envelope_mono ht (by dsimp [q]; linarith))).trans hvertex)))
  have hKnonneg : 0 ≤ K :=
    nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ (Fintype.card (V i) : ℝ)).trans hiV.2.1) hN
  have htBound : 2 * Cmix i * f⁻¹ * K ≤ dStar i / 4 := by
    have hmixScale : 8 * K' * e ^ 2 < f := envelope_step hq.le (by linarith) htMix
    have hdivide : 2 * e * K' / f ≤ e⁻¹ / 4 := by
      apply (div_le_iff₀ hf).mpr
      have hprod : 2 * e * K' * (4 * e) ≤ f := by nlinarith only [hmixScale]
      have hquot := (le_div_iff₀ (show 0 < 4 * e by positivity)).mpr hprod
      convert hquot using 1
      ring
    calc
      2 * Cmix i * f⁻¹ * K = 2 * Cmix i * K / f := by ring
      _ ≤ 2 * e * K' / f := by
        gcongr
        exact le_max_right _ _
      _ ≤ e⁻¹ / 4 := hdivide
      _ ≤ dStar i / 4 := by gcongr
  refine ⟨hcS, hdS, le_rfl, le_rfl, htBound, hcutBound,
    hchoose g⁻¹ le_rfl (lt_min_iff.mp hcutBound).2.le, ?_⟩
  intro U hU
  have hUK : (U.card : ℝ) / graphScale (G i) ≤ K := by
    apply (div_le_iff₀ hN).mpr
    exact (by exact_mod_cast Finset.card_le_univ U : (U.card : ℝ) ≤
      Fintype.card (V i)).trans hiV.2.1
  refine ⟨?_, ?_⟩
  · rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hUK (by positivity)).trans
      (htBound.trans (by
        gcongr
        exact hU.2.2.2.1))
  · obtain ⟨L₀, hlog, hLayers⟩ := logarithmic_layers hU
      ((inv_pos.mpr he).trans_le hseedBound) (inv_pos.mpr hf) (inv_pos.mpr hg)
      (inv_le_one_of_one_le₀ (envelope_one_le ht)) hdS (lt_min_iff.mp hcutBound).1
    refine ⟨L₀, hlog, hlog.trans ?_, hLayers⟩
    refine le_trans ?_ (spectral_log_bound hQ₁.le hK' ht htLayer)
    apply mul_le_mul_of_nonneg_left _ layerConstant_pos.le
    apply add_le_add_right
    apply Real.log_le_log (by positivity)
    gcongr
    exact max_le_max le_rfl hUK

end OrdinaryV89.SpectralReach

universe v8_closure_6f0c7628768c10ae_u0 v8_closure_6f0c7628768c10ae_u1 v8_closure_6f0c7628768c10ae_u2 v8_closure_6f0c7628768c10ae_u3 v8_closure_6f0c7628768c10ae_u4
theorem _root_.«OrdinaryV89».«SpectralReach».«reach» : _root_.«OrdinaryV89».«SpectralReachSpec».«reachStatement».{v8_closure_6f0c7628768c10ae_u0, v8_closure_6f0c7628768c10ae_u1, v8_closure_6f0c7628768c10ae_u2, v8_closure_6f0c7628768c10ae_u3, v8_closure_6f0c7628768c10ae_u4} :=
  @_root_.«OrdinaryV89».«SpectralReach».«reach_conditional».{v8_closure_6f0c7628768c10ae_u0, v8_closure_6f0c7628768c10ae_u1, v8_closure_6f0c7628768c10ae_u2, v8_closure_6f0c7628768c10ae_u3, v8_closure_6f0c7628768c10ae_u4} (@_root_.«OrdinaryV89».«SpectralExpansion».«expansion».{v8_closure_6f0c7628768c10ae_u0, v8_closure_6f0c7628768c10ae_u1, v8_closure_6f0c7628768c10ae_u2, v8_closure_6f0c7628768c10ae_u3, v8_closure_6f0c7628768c10ae_u4})
