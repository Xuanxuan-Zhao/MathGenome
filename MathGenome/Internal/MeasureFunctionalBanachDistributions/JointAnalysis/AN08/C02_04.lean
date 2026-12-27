import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C02_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.DualFormula
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.UniformFrechetNorm
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace JointAnalysis.AN08.Moduli
open ExpandedFA.P1 Filter
open scoped Topology
universe u v

theorem dualSmoothPower : Spec.dualSmoothPower.{u,v} := by
  intro 𝕜 E _ _ _ _ p q c hp hq hc h t ht
  have pq := (Real.holderConjugate_iff_eq_conjExponent hp).2 hq
  have hp' := pq.pos
  change rho 𝕜 (E →L[𝕜] 𝕜) t ≤ _
  rw [dualFormula 𝕜 E t ht]
  apply csSup_le
  · exact ⟨_, 0, le_rfl, by norm_num, rfl⟩
  rintro _ ⟨ε, he, he₂, rfl⟩
  let a := t / (2 * c * p)
  have ha : 0 ≤ a := by unfold a; positivity
  have hy := Real.young_inequality_of_nonneg he ha pq
  have h1 : ε * a * (c * p) = t * ε / 2 := by unfold a; field_simp
  have h2 : ε ^ p / p * (c * p) = c * ε ^ p := by field_simp
  have h3 : a ^ q / q * (c * p) = (p - 1) * c * a ^ q := by
    rw [← pq.div_conj_eq_sub_one]
    ring
  have hb := mul_le_mul_of_nonneg_right hy (mul_pos hc hp').le
  rw [add_mul, h1, h2, h3] at hb
  exact sub_le_iff_le_add.mpr (hb.trans (by rw [add_comm]; exact add_le_add_right (h ε he he₂) _))

theorem convexPower : Spec.convexPower.{u,v} := by
  intro 𝕜 E _ _ _ _ p q C hp hq hC h ε he he₂
  have pq := (Real.holderConjugate_iff_eq_conjExponent hp).2 hq
  have hq' := pq.symm.pos
  let a := ε / (2 * C * q)
  have ha : 0 ≤ a := by unfold a; positivity
  let t := a ^ (p - 1)
  have ht : 0 ≤ t := Real.rpow_nonneg ha _
  have hpow : t ^ q = a ^ p := by
    unfold t
    rw [← Real.rpow_mul ha, pq.sub_one_mul_conj]
  have hmul : t * a = a ^ p := by
    unfold t
    rw [← Real.rpow_add_one' ha (by simpa using pq.ne_zero), sub_add_cancel]
  have hval : t * ε / 2 = a ^ p * C * q := by
    rw [← hmul]
    unfold a
    field_simp
  have hb : rho 𝕜 (E →L[𝕜] 𝕜) t ≤ C * t ^ q := h t ht
  rw [dualFormula 𝕜 E t ht] at hb
  have hbdd : BddAbove {r : ℝ | ∃ e : ℝ, 0 ≤ e ∧ e ≤ 2 ∧ r = t * e / 2 - delta 𝕜 E e} := by
    refine ⟨t, ?_⟩
    rintro _ ⟨e, h0, h2, rfl⟩
    rw [convexity_ball 𝕜 E e h0 h2, sub_le_comm]
    apply le_csInf (RotundDefinitions.convexityDeficits_nonempty 𝕜 E h2)
    rintro _ ⟨x, y, hx, hy, _, rfl⟩
    rw [C14UniformConvexity.norm_midpoint_eq_half]
    linarith [norm_add_le x y, mul_le_mul_of_nonneg_left h2 ht]
  have hl : t * ε / 2 - delta 𝕜 E ε ≤ C * t ^ q :=
    (le_csSup hbdd ⟨ε, he, he₂, rfl⟩).trans hb
  rw [hval, hpow] at hl
  change (q - 1) * C * a ^ p ≤ delta 𝕜 E ε
  linarith only [hl]

theorem supportPower : Spec.supportPower.{u,v} := by
  intro 𝕜 E _ _ _ _ s M t₀ hs ht₀ h
  have hM : 0 ≤ M := by
    have hprod : 0 ≤ M * t₀ ^ s := (le_max_left _ _).trans (h t₀ ht₀.le le_rfl)
    exact nonneg_of_mul_nonneg_left hprod (Real.rpow_pos_of_pos ht₀ _)
  constructor
  · apply (smoothness_limit 𝕜 E).2
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hu : Tendsto (fun t : ℝ => M * t ^ (s - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ht.rpow_const_nhds_zero (sub_pos.mpr hs)).const_mul M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact div_nonneg (show 0 ≤ rho 𝕜 E t from le_max_left _ _) (le_of_lt ht')
    · filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds ht₀)] with t ht' hlt
      have hp : 0 < t := ht'
      rw [Real.rpow_sub_one hp.ne', ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h t hp.le (le_of_lt hlt)) hp.le
  intro x y f g hx hy hf hg hfx hgy hd hsmall
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let d := ‖x - y‖
  let B := (2 : ℝ) ^ (s + 1) * M * d ^ (s - 1)
  have hd' : 0 < d := hd
  have hB : d * B = 2 * (M * (2 * d) ^ s) := by
    unfold B
    rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_sub_one hd'.ne',
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd'.le]
    field_simp
  rw [norm_sub_rev f g]
  change ‖g - f‖ ≤ B
  by_contra! hbad
  obtain ⟨z, hz, hz'⟩ := (UniformConvexSmoothDuals.evaluationPair 𝕜 E).right_approx
    (g - f) (‖g - f‖ - B) (sub_pos.mpr hbad)
  change ‖g - f‖ - (‖g - f‖ - B) < RCLike.re ((g - f) z) at hz'
  rw [sub_sub_cancel, sub_apply, map_sub] at hz'
  let w := y - x + (d : 𝕜) • z
  have hw : ‖w‖ ≤ 2 * d := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev y x, norm_smul, RCLike.norm_ofReal, abs_of_pos hd']
    change d + d * ‖z‖ ≤ 2 * d
    linarith only [mul_le_of_le_one_right hd'.le hz]
  have hr := (UniformFrechetNorm.support_remainder x w hx f hf hfx).2
  have hu := hr.trans (mul_le_mul_of_nonneg_left
    ((h ‖w‖ (norm_nonneg _) (hw.trans (by unfold d; linarith only [hsmall]))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hw (by linarith : 0 ≤ s)) hM))
    (by norm_num : (0 : ℝ) ≤ 2))
  have hlo := GateauxNormDerivative.support_lower y z g hg.le (by simpa [hy] using hgy) d
  rw [hy] at hlo
  have hfy := GateauxNormDerivative.re_apply_le_norm f hf.le y
  rw [hy] at hfy
  rw [show x + w = y + (d : 𝕜) • z by unfold w; abel, ← hB] at hu
  unfold w at hu
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hfx, RCLike.one_re,
    RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero] at hu
  linarith only [hu, hlo, hfy, mul_lt_mul_of_pos_left hz' hd']

end JointAnalysis.AN08.Moduli
