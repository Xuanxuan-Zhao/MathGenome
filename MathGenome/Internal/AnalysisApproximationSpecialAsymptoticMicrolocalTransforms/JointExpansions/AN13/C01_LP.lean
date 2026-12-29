import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_ATTAINMENT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.LpConvex
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.LpVariation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace JointExpansions.AN13

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}

private theorem lineIntegral [Fact (1 ≤ p)] (hp : 1 < p) (ht : p < ∞)
    (r w : Lp 𝕜 p μ) (t : ℝ) :
    (∫ x, ‖r x - t • w x‖ ^ p.toReal ∂μ) = ‖r - t • w‖ ^ p.toReal := by
  have h0 := (zero_lt_one.trans hp).ne'
  have hn : 0 ≤ ∫ x, ‖(r - t • w) x‖ ^ p.toReal ∂μ :=
    integral_nonneg fun _ => by positivity
  rw [Lp.norm_def, (Lp.memLp _).eLpNorm_eq_integral_rpow_norm h0 ht.ne,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hn _),
    Real.rpow_inv_rpow hn (ENNReal.toReal_pos h0 ht.ne).ne']
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub r (t • w), Lp.coeFn_smul t w] with x hx hy
  simp only [hx, Pi.sub_apply, hy, Pi.smul_apply]

theorem bestApproximationLp :
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} (hp : 1 < p) (_ : p < ∞),
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ∀ (V : Submodule 𝕜 (Lp 𝕜 p μ)) [FiniteDimensional 𝕜 V] (f : Lp 𝕜 p μ),
      (∃! v, IsBest f (V : Set _) v) ∧
      ∀ v ∈ V, IsBest f (V : Set _) v ↔
        ∀ w ∈ V, ∫ x, ‖(f - v) x‖ ^ (p.toReal - 2) •
          (conj ((f - v) x) * w x) ∂μ = 0 := by
  intro X m μ 𝕜 k p hp ht
  let _ : Fact (1 ≤ p) := ⟨hp.le⟩
  intro V hV f
  have hq : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht.ne).2 hp
  have hpos := zero_lt_one.trans hq
  constructor
  · let _ : StrictConvexSpace ℝ (Lp 𝕜 p μ) := strictConvexSpaceLp μ 𝕜 hp ht
    obtain ⟨v, hv⟩ := exists_isBest_of_finiteDimensional V f
    exact ⟨v, hv, fun u hu => hu.unique (V.restrictScalars ℝ).convex hv⟩
  intro v hv
  let r := f - v
  have variation (w : Lp 𝕜 p μ) :=
    lpVariation hq (by rw [ENNReal.ofReal_toReal ht.ne]; exact Lp.memLp r :
      MemLp r (.ofReal p.toReal) μ)
      (by rw [ENNReal.ofReal_toReal ht.ne]; exact Lp.memLp w :
      MemLp w (.ofReal p.toReal) μ)
  constructor
  · intro hbest
    have vanishes (w : Lp 𝕜 p μ) (hw : w ∈ V) :
        RCLike.re (∫ x, ‖r x‖ ^ (p.toReal - 2) • (conj (r x) * w x) ∂μ) = 0 := by
      have hm : IsLocalMin (fun t : ℝ => ∫ x, ‖r x - t • w x‖ ^ p.toReal ∂μ) 0 := by
        apply Filter.Eventually.of_forall
        intro t
        dsimp only
        rw [lineIntegral hp ht, lineIntegral hp ht, zero_smul, sub_zero]
        apply Real.rpow_le_rpow (norm_nonneg _) _ hpos.le
        unfold r
        rw [sub_sub]
        exact ((isBest_iff _ _ _).mp hbest).2 _ (V.add_mem hv
          ((V.restrictScalars ℝ).smul_mem t hw))
      exact (mul_eq_zero.mp (hm.hasDerivAt_eq_zero (variation w).2.2)).resolve_left
        (neg_ne_zero.mpr hpos.ne')
    intro w hw
    let z := ∫ x, ‖r x‖ ^ (p.toReal - 2) • (conj (r x) * w x) ∂μ
    change z = 0
    by_contra hz
    have he : (∫ x, ‖r x‖ ^ (p.toReal - 2) • (conj (r x) * (z⁻¹ • w) x) ∂μ) =
        z⁻¹ * z := by
      unfold z
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul z⁻¹ w] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul,
        RCLike.real_smul_eq_coe_mul]
      ring
    have h := vanishes _ (V.smul_mem z⁻¹ hw)
    rw [he, inv_mul_cancel₀ hz, RCLike.one_re] at h
    exact one_ne_zero h
  · intro h
    refine (isBest_iff _ _ _).mpr ⟨hv, ?_⟩
    intro u hu
    obtain ⟨_, hc, hd⟩ := variation (u - v)
    have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) zero_lt_one hd
    have he := h _ (V.sub_mem hu hv)
    change (∫ x, ‖r x‖ ^ (p.toReal - 2) • (conj (r x) * (u - v) x) ∂μ) = 0 at he
    rw [he, map_zero, mul_zero, slope_def_field] at hs
    rw [lineIntegral hp ht, lineIntegral hp ht] at hs
    simp only [sub_zero, div_one, one_smul, zero_smul,
      sub_nonneg, r, sub_sub_sub_cancel_right] at hs
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hpos).mp hs

end JointExpansions.AN13
