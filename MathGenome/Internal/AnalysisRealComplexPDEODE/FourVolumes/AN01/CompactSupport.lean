import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D02_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.CompactSupport

open Set MeasureTheory Filter Function
open D11.Ch12.NormalizedStieltjes

namespace FourVolumes.AN01

variable (F : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hF : BV F a b)
  (hc : RightContinuousOn F a b)

include hab hF hc

theorem compactNormalization_nbv : NBV (compactNormalization F a b) := by
  apply D11.Ch12.NormalizedStieltjes.compactNormalization_nbv F hab.le hF
  intro x hx
  rcases hx.2.eq_or_lt with rfl | hxb
  · apply continuousWithinAt_singleton.mono
    exact fun y hy => Set.mem_singleton_iff.mpr (le_antisymm hy.1.2 hy.2)
  · apply (hc x ⟨hx.1, hxb⟩).insert.mono
    intro y hy
    rcases (show x ≤ y from hy.2).eq_or_lt with he | hl
    · exact Or.inl he.symm
    · exact Or.inr ⟨hl, hy.1.2⟩

theorem dF_Ioc (u v : ℝ) (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) :
    dF F a b (Ioc u v) = F v - F u := by
  have h := (compact_values F hab.le).2.1
  unfold dF
  rw [stieltjesMeasure_Ioc _ (compactNormalization_nbv F a b hab hF hc) u v huv,
    compactNormalization, h v ⟨hau.trans huv.le, hvb⟩, h u ⟨hau, huv.le.trans hvb⟩, sub_sub_sub_cancel_right]

theorem dF_totalVariation_Ioc (u v : ℝ) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    (dF F a b).totalVariation (Ioc u v) = variation F u v := by
  unfold dF
  rw [stieltjesMeasure_totalVariation_Ioc _ (compactNormalization_nbv F a b hab hF hc) u v huv]
  unfold variation
  rw [D11.Ch12.variation_eq_eVariationOn, D11.Ch12.variation_eq_eVariationOn]
  refine Eq.trans (eVariationOn.eq_of_eqOn ?_) (variation_sub_const F (F a) (Icc u v))
  intro x hx
  exact (compact_values F hab.le).2.1 x ⟨hau.trans hx.1, hx.2.trans hvb⟩

/-- The clamped function has at most the variation already attained on (a,b]. -/
theorem dF_totalVariation_compl_Ioc :
    (dF F a b).totalVariation (Ioc a b)ᶜ = 0 := by
  rw [measure_compl measurableSet_Ioc (measure_ne_top _ _),
    dF_totalVariation_Ioc F a b hab hF hc a b le_rfl hab.le le_rfl]
  apply tsub_eq_zero_of_le
  rw [totalVariation_eq_variation]
  exact (variation_global _ (compactNormalization_nbv F a b hab hF hc)).trans_le
    (compactNormalization_variation_le F hab.le)

theorem dF_singleton (x : ℝ) (hx : x ∈ Ioc a b) :
    dF F a b {x} = jump F x := by
  have ht := tendsto_leftLim_of_tendsto ((D11.Ch12.bv_one_sided_limits F hab hF).1 x hx)
  have hl : leftLim (compactNormalization F a b) x = leftLim F x - F a := by
    apply leftLim_eq_of_tendsto
    apply (ht.sub_const (F a)).congr'
    filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
    exact ((compact_values F hab.le).2.1 y ⟨hy.1.le, hy.2.le.trans hx.2⟩).symm
  unfold dF
  rw [stieltjesMeasure_singleton _ (compactNormalization_nbv F a b hab hF hc)]
  unfold jump
  rw [hl, compactNormalization, (compact_values F hab.le).2.1 x ⟨hx.1.le, hx.2⟩, sub_sub_sub_cancel_right]

end FourVolumes.AN01
