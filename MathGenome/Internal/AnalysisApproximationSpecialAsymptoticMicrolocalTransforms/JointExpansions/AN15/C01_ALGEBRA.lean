import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C01_ALGEBRA
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.PowerRing
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.TaylorComposition

open Filter
open scoped Topology
namespace JointExpansions.AN15
open TaylorSpec
universe u v

private theorem powersFormScale : IsScale (fun j h => h ^ j) := by
  intro j
  have hp : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  refine ⟨hp.mono (fun h hh => pow_pos hh j), ?_⟩
  have ht : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi 0) tendsto_id)
  apply ht.congr'
  filter_upwards [hp] with h hh
  simp only [uniformNorm, iSup_const, Real.norm_eq_abs, abs_of_pos (mul_pos (pow_pos hh j) hh),
    ← ENNReal.ofReal_div_of_pos (pow_pos hh j), pow_succ, mul_div_cancel_left₀ _ (pow_pos hh j).ne']

theorem powerExpansion_iff_hasExpansion {P : Type u} {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → P → E} {a : ℕ → P → E} :
    PowerExpansion F a ↔ HasExpansion F a (fun j h => h ^ j) := by
  constructor
  · intro h
    exact (hasExpansion_iff_uniformBigO powersFormScale h.1).mpr h.2
  · intro h
    exact ⟨h.2.1, (hasExpansion_iff_uniformBigO h.1 h.2.1).mp h⟩

theorem powerSeriesAlgebra : AlgebraSpec.powerSeriesAlgebra.{u,v} := by
  refine ⟨?_, ?_, ?_, taylorComposition⟩
  · intro P K _ _ F G a b ha hb
    have hf := powerExpansion_iff_hasExpansion.mp ha
    have hg := powerExpansion_iff_hasExpansion.mp hb
    exact ⟨powerExpansion_iff_hasExpansion.mpr (powerAdd hf hg),
      powerExpansion_iff_hasExpansion.mpr (powerMul hf hg)⟩
  · intro P K _ _ F a m ha hm hl
    obtain ⟨b, h0, hs, hb⟩ := powerInv (powerExpansion_iff_hasExpansion.mp ha) hm hl
    exact ⟨b, h0, hs, powerExpansion_iff_hasExpansion.mpr hb⟩
  · intro P F a Φ r ha hr hs hb
    have hc := taylorComposition (Φ := Φ) ha hr
      (by simpa only [Real.ball_eq_Ioo] using hs)
      (by simpa only [Real.ball_eq_Ioo, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hb)
    unfold coeff at hc
    simpa only [term, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul] using hc

end JointExpansions.AN15
