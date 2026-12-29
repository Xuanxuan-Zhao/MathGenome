import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C01_FROSTMAN
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_HAUSDORFF
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.GrowthLimit

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace A056
open FrostmanSpec (growth)

variable {n : ℕ} {s : ℝ} {K : Set (E n)}

theorem mass_bound (hs : 0 < s) (hK : IsCompact K)
    {ν : Measure (E n)} {C : ℝ≥0∞} (hC : C < ∞)
    (hg : ∀ x : E n, ∀ r : ℝ, 0 < r → ν (ball x r) ≤ C * ENNReal.ofReal r ^ s) :
    ν K ≤ C / c s * H s K := by
  -- The right limit also applies to members of diameter zero.
  have bound (A : Set (E n)) (ha : ediam A ≠ ∞) : ν A ≤ C * ediam A ^ s := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    have t : Tendsto (fun r : ℝ => r) (𝓝[>] (diam A)) (𝓝 (diam A)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have lim := ENNReal.Tendsto.const_mul ((ENNReal.tendsto_ofReal t).ennrpow_const s)
      (Or.inr hC.ne)
    rw [diam, ENNReal.ofReal_toReal ha] at lim
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with r hr
    change diam A < r at hr
    exact (measure_mono (show A ⊆ ball x r from fun y hy =>
      mem_ball.mpr ((dist_le_diam_of_mem' ha hy hx).trans_lt hr))).trans
        (hg x r (diam_nonneg.trans_lt hr))
  rw [H, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.div_mul_cancel (c_pos s).ne' (c_lt_top s).ne]
  by_cases hz : C = 0
  · simpa [hz] using bound K hK.isBounded.ediam_ne_top
  have hμ : C⁻¹ • ν ≤ Measure.hausdorffMeasure s := by
    apply Measure.le_hausdorffMeasure s _ 1 one_pos
    intro A ha
    rw [Measure.smul_apply, smul_eq_mul]
    apply (mul_le_mul_right (bound A (ha.trans_lt ENNReal.one_lt_top).ne) C⁻¹).trans
    rw [← mul_assoc, ENNReal.inv_mul_cancel hz hC.ne, one_mul]
  have h := mul_le_mul_right (Measure.le_iff.mp hμ K hK.measurableSet) C
  rwa [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hz hC.ne,
    one_mul] at h

theorem mass_distribution (hs : 0 < s) (hK : IsCompact K) (hg : growth s K) :
    0 < H s K := by
  obtain ⟨ν, _, hn, hc, C, hC, hb⟩ := hg
  have h := mass_bound hs hK hC hb
  have he := measure_add_measure_compl (μ := ν) hK.measurableSet
  rw [hc, add_zero] at he
  by_contra! hz
  rw [nonpos_iff_eq_zero.mp hz, mul_zero, he] at h
  exact (Measure.measure_univ_ne_zero.mpr hn) (nonpos_iff_eq_zero.mp h)

theorem frostman (hs : 0 < s) (hsn : s ≤ n) (hK : IsCompact K) (h : 0 < H s K) :
    growth s K := by
  obtain ⟨ν, hf, hn, hc, hb⟩ := Dyadic.growthLimit n s hs hsn K hK h
  refine ⟨ν, hf, hn, hc, 4 ^ n * ENNReal.ofReal 2 ^ s, ?_, ?_⟩
  · exact ENNReal.mul_lt_top (by finiteness)
      (ENNReal.rpow_lt_top_of_nonneg hs.le ENNReal.ofReal_ne_top)
  intro x r hr
  simpa only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ hs.le, mul_assoc] using hb x r hr

theorem dimH_growth (hK : IsCompact K) :
    dimH K = ⨆ (t : ℝ≥0) (_ : 0 < t) (_ : growth t K), (t : ℝ≥0∞) := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨t, hlt, ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hp : 0 < t := ENNReal.coe_pos.mp (bot_le.trans_lt hlt)
    have hd : dimH K ≤ (n : ℝ≥0∞) := by
      simpa only [Real.dimH_univ_eq_finrank, E, finrank_euclideanSpace_fin] using
        dimH_mono (subset_univ K)
    have hn : t ≤ (n : ℝ≥0) := ENNReal.coe_le_coe.mp (by
      rw [ENNReal.coe_natCast]
      exact ht.le.trans hd)
    have hg : growth t K := frostman (by exact_mod_cast hp) (by exact_mod_cast hn) hK
      (by rw [H_of_lt_dimH ht]; exact ENNReal.zero_lt_top)
    exact hlt.not_ge (le_iSup_of_le t (le_iSup_of_le hp (le_iSup_of_le hg le_rfl)))
  · refine iSup_le fun t => iSup_le fun hp => iSup_le fun hg => ?_
    by_contra! h
    exact (mass_distribution (by exact_mod_cast hp) hK hg).ne' (H_of_dimH_lt h)

end A056
