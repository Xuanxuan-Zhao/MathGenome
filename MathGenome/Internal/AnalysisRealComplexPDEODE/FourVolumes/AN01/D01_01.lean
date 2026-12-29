import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.VariationDefs

open Set Specs.SingleVariableAnalysis.Ch02.OneSided

namespace FourVolumes.AN01

private theorem bv_iff_total (F : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    BV F a b ↔ SingleVariableAnalysis.BV.HasBoundedVariation F a b := by
  change variation F a b < ⊤ ↔ SingleVariableAnalysis.BV.totalVariation F a b < ⊤
  rw [variation_eq_totalVariation F hab]

theorem variation_additive :
  ∀ (F : ℝ → ℝ) {u w v : ℝ}, u ≤ w → w ≤ v →
    variation F u v = variation F u w + variation F w v := by
  intro F u w v huw hwv
  rw [variation_eq_totalVariation F (huw.trans hwv), variation_eq_totalVariation F huw,
    variation_eq_totalVariation F hwv]
  exact SingleVariableAnalysis.BV.totalVariation_additive F huw hwv

theorem bv_subinterval :
  ∀ {a b u v : ℝ} {F : ℝ → ℝ}, BV F a b → a ≤ u → u ≤ v → v ≤ b → BV F u v := by
  intro a b u v F hf hau huv hvb
  rw [bv_iff_total F huv]
  exact SingleVariableAnalysis.BV.hasBoundedVariation_subinterval F
    ((bv_iff_total F (hau.trans (huv.trans hvb))).mp hf) hau huv hvb

theorem variation_growth :
  ∀ (F : ℝ → ℝ) {a b : ℝ}, a < b → BV F a b →
    let V := fun x => (variation F a x).toReal
    MonotoneOn V (Icc a b) ∧
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → |F v - F u| ≤ V v - V u := by
  intro F a b hab hf V
  have bound : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → |F v - F u| ≤ V v - V u := by
    intro u hu v hv huv
    dsimp only [V]
    rw [variation_eq_totalVariation F hv.1, variation_eq_totalVariation F hu.1]
    exact SingleVariableAnalysis.BV.abs_sub_le_variationFunction_increment F hab.le
      ((bv_iff_total F hab.le).mp hf) hu hv huv
  exact ⟨fun {u} hu {v} hv huv =>
    sub_nonneg.mp ((abs_nonneg _).trans (bound u hu v hv huv)), bound⟩

theorem jordan_canonical :
  ∀ (F : ℝ → ℝ) {a b : ℝ}, a < b → BV F a b →
    let V := fun x => (variation F a x).toReal
    let P := fun x => (V x + F x - F a) / 2
    let N := fun x => (V x - F x + F a) / 2
    MonotoneOn P (Icc a b) ∧ MonotoneOn N (Icc a b) ∧ P a = 0 ∧ N a = 0 ∧
      ∀ x ∈ Icc a b, F x = F a + P x - N x ∧
        P x ∈ Icc 0 (P b) ∧ N x ∈ Icc 0 (N b) := by
  intro F a b hab hf V P N
  obtain ⟨hp, hn, he, hpa, hna⟩ := SingleVariableAnalysis.BV.jordan_canonical F hab.le
    ((bv_iff_total F hab.le).mp hf)
  have ep : EqOn P (SingleVariableAnalysis.BV.positiveComponent F a) (Icc a b) := by
    intro x hx
    dsimp only [P, V]
    rw [variation_eq_totalVariation F hx.1]
    rfl
  have en : EqOn N (SingleVariableAnalysis.BV.negativeComponent F a) (Icc a b) := by
    intro x hx
    dsimp only [N, V]
    rw [variation_eq_totalVariation F hx.1]
    rfl
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  refine ⟨hp.congr ep.symm, hn.congr en.symm, (ep ha).trans hpa, (en ha).trans hna, ?_⟩
  intro x hx
  rw [ep hx, en hx, ep hb, en hb]
  exact ⟨he x hx, ⟨hpa ▸ hp ha hx hx.1, hp hx hb hx.2⟩,
    ⟨hna ▸ hn ha hx hx.1, hn hx hb hx.2⟩⟩

theorem jordan_iff :
  ∀ (F : ℝ → ℝ) {a b : ℝ}, a < b →
    (BV F a b ↔ ∃ U W : ℝ → ℝ, MonotoneOn U (Icc a b) ∧ MonotoneOn W (Icc a b) ∧
      ∀ x ∈ Icc a b, F x = U x - W x) := by
  intro F a b hab
  exact (bv_iff_total F hab.le).trans (SingleVariableAnalysis.BV.jordan_iff F hab.le)

theorem bv_regularity :
  ∀ (F : ℝ → ℝ) {a b : ℝ}, a < b → BV F a b →
    (∀ x ∈ Icc a b, |F x| ≤ |F a| + (variation F a b).toReal) ∧
    (∀ c ∈ Ioc a b, ∃ L : ℝ, leftRelativeLimitValue F (Icc a b) c L) ∧
    (∀ c ∈ Ico a b, ∃ L : ℝ, rightRelativeLimitValue F (Icc a b) c L) ∧
    Set.Countable {c ∈ Icc a b | ¬ ContinuousWithinAt F (Icc a b) c} := by
  intro F a b hab hf
  have h := (bv_iff_total F hab.le).mp hf
  refine ⟨?_, SingleVariableAnalysis.BV.finite_left_limits F hab.le h,
    SingleVariableAnalysis.BV.finite_right_limits F hab.le h,
    SingleVariableAnalysis.BV.countable_discontinuities F hab.le h⟩
  rw [variation_eq_totalVariation F hab.le]
  simpa only [Real.norm_eq_abs] using
    SingleVariableAnalysis.BV.norm_le_start_add_totalVariation F hab.le h

end FourVolumes.AN01
