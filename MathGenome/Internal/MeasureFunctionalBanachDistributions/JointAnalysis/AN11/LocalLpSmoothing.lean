import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LocalLpSmoothing
import MathGenome.Internal.FourierSobolev.P102.U2.ApproximateIdentities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open MeasureTheory Filter P102.U4 Set Metric
open scoped Topology ENNReal ContDiff
namespace JointAnalysis.AN11

variable {d : ℕ}

private def scaled (ρ : Space d → ℝ) (ε : ℝ) (x : Space d) : ℂ :=
  ((ε ^ d)⁻¹ * ρ (ε⁻¹ • x) : ℝ)

private lemma scaled_radius {ρ : Space d → ℝ}
    (hs : tsupport ρ ⊆ closedBall 0 1) {ε : ℝ} (he : 0 < ε)
    {x : Space d} (hx : scaled ρ ε x ≠ 0) : ‖x‖ ≤ ε := by
  have ha : ρ (ε⁻¹ • x) ≠ 0 := fun h => hx (by simp [scaled, h])
  have hb := hs (subset_tsupport ρ ha)
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr he), inv_mul_le_iff₀ he, mul_one] at hb
  exact hb

private lemma scaled_conditions (ρ : Space d → ℝ) (hc : ContDiff ℝ ∞ ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hi : (∫ x, ρ x) = 1)
    (hs : tsupport ρ ⊆ closedBall 0 1) :
    P102.U2.ApproximateIdentitiesExpected.Conditions volume (scaled ρ) := by
  have mass (ε : ℝ) (he : 0 < ε) :
      (∫ x, (ε ^ d)⁻¹ * ρ (ε⁻¹ • x)) = 1 := by
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume ρ he.le, hi]
    simp [Space, smul_eq_mul, he.ne']
  refine ⟨?_, ?_, ⟨1, zero_le_one, ?_⟩, ?_⟩
  · intro ε he
    have c : Continuous (scaled ρ ε) := by
      unfold scaled
      exact Complex.continuous_ofReal.comp
        (continuous_const.mul (hc.continuous.comp (continuous_const_smul ε⁻¹)))
    apply c.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact scaled_radius hs he hx
  · intro ε he
    unfold scaled
    rw [integral_complex_ofReal, mass ε he, Complex.ofReal_one]
  · intro ε he
    have h (x : Space d) : ‖scaled ρ ε x‖ = (ε ^ d)⁻¹ * ρ (ε⁻¹ • x) := by
      rw [scaled, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (hn _))]
    simp_rw [h]
    exact (mass ε he).le
  · intro δ hδ
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hδ)] with ε he hed
    symm
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [norm_eq_zero]
    by_contra h
    have hl := scaled_radius hs he h
    rw [← dist_zero_right] at hl
    exact (hl.trans hed.le).not_gt hx

/-- The regular distribution pairing converges in Lᵖ on each compact in U. -/
theorem localLpSmoothing : Expected.localLpSmoothing := by
  intro d U hU p hp hpt f hf ρ hc hn hi hs K hK hKU
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  let L := cthickening r K
  let g := L.indicator f
  have hL : IsCompact L := hK.cthickening
  have hg : MemLp g p volume :=
    (memLp_indicator_iff_restrict hL.measurableSet.nullMeasurableSet).mpr (hf L hL hrU)
  have ht := (P102.U2.ApproximateIdentities.lp_recovery volume (scaled ρ)
    (scaled_conditions ρ hc hn hi hs) p hp hpt g hg).2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hr)] with ε he her
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have hxL : x ∈ L := mem_cthickening_of_dist_le x x r K hx (by simpa using hr.le)
  change (∫ y in U, f y * scaled ρ ε (x - y)) - f x =
    (∫ y, scaled ρ ε (x - y) * g y) - g x
  rw [show g x = f x from indicator_of_mem hxL f, ← integral_indicator hU.measurableSet]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : y ∈ L
    · simp only [indicator_of_mem (hrU hy), g, indicator_of_mem hy, mul_comm]
    · have hz : scaled ρ ε (x - y) = 0 := by
        by_contra h
        apply hy
        apply mem_cthickening_of_dist_le y x r K hx
        rw [dist_comm, dist_eq_norm]
        exact (scaled_radius hs he h).trans her.le
      simp [indicator, hz]

end JointAnalysis.AN11
