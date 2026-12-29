import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C03_RECTIFIABLE_MEASURE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_APPROXIMATE_TANGENT_CRITERION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_DENSITY_BOUNDS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BallStratumComparison

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace A056
namespace RectifiableMeasure
variable {n m : ℕ} {μ : Measure (E n)}

private def bounds (m : ℕ) (μ : Measure (E n)) (a b : ℝ≥0∞) (R : ℝ) (x : E n) :=
  ∀ r : ℝ, 0 < r → r < R →
    a * ω m * ENNReal.ofReal r ^ m ≤ μ (ball x r) ∧
    μ (ball x r) ≤ b * ω m * ENNReal.ofReal r ^ m

private lemma closedBounds (a b : ℝ≥0∞) (R : ℝ) :
    IsClosed {x | bounds m μ a b R x} := by
  apply isClosed_of_closure_subset
  intro x hx
  let S := {x | bounds m μ a b R x}
  have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  intro r hr hR
  have hd : Tendsto (fun y => dist y x) (𝓝[S] x) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := S)
      (continuous_id.dist (continuous_const (y := x)) |>.tendsto x))
  have hsub : Tendsto (fun y => r - dist y x) (𝓝[S] x) (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).sub hd
  have hadd : Tendsto (fun y => r + dist y x) (𝓝[S] x) (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).add hd
  have hp : ENNReal.ofReal r ^ m ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'
  constructor
  · apply le_of_tendsto (ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.pow (n := m) (ENNReal.tendsto_ofReal hsub)) (.inl hp))
    filter_upwards [self_mem_nhdsWithin, hsub.eventually (lt_mem_nhds hr),
      hsub.eventually (gt_mem_nhds hR)] with y hy h₁ h₂
    exact (hy _ h₁ h₂).1.trans (measure_mono (ball_subset_ball' (sub_add_cancel _ _).le))
  · apply ge_of_tendsto (ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.pow (n := m) (ENNReal.tendsto_ofReal hadd)) (.inl hp))
    filter_upwards [self_mem_nhdsWithin, hadd.eventually (lt_mem_nhds hr),
      hadd.eventually (gt_mem_nhds hR)] with y hy h₁ h₂
    exact (measure_mono (ball_subset_ball' (by rw [dist_comm x y]))).trans (hy _ h₁ h₂).2

private def piece (m : ℕ) (μ : Measure (E n)) (k : ℕ) :=
  ball (0 : E n) k ∩ {x | bounds m μ (k + 1 : ℝ≥0∞)⁻¹ (k + 1) (1 / (k + 1 : ℝ)) x}

private lemma covered {x : E n} {c : ℝ≥0∞} (hc : 0 < c) (hf : c < ∞)
    (hd : hasDensity m μ x c) : x ∈ ⋃ k, piece m μ k := by
  obtain ⟨j, hj⟩ := exists_nat_gt (dist x 0)
  obtain ⟨i, hi, hi'⟩ := ((ENNReal.tendsto_nat_nhds_top.eventually (lt_mem_nhds hf)).and
    (ENNReal.tendsto_nat_nhds_top.eventually
      (lt_mem_nhds (show c⁻¹ < ∞ from lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hc.ne'))))).exists
  have hlo : (i : ℝ≥0∞)⁻¹ < c := ENNReal.inv_lt_iff_inv_lt.mpr hi'
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hd (Ioo_mem_nhds hlo hi))
  obtain ⟨k, hk, hk', hkδ⟩ := ((eventually_ge_atTop j).and
    ((eventually_ge_atTop i).and
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (show 0 < δ from hδ))))).exists
  refine mem_iUnion.mpr ⟨k, mem_ball.mpr (hj.trans_le (Nat.cast_le.mpr hk)), ?_⟩
  intro r hr hr'
  have hh : densityRatio m μ x r ∈ Ioo (i : ℝ≥0∞)⁻¹ i := h ⟨hr, hr'.trans hkδ⟩
  have hik : (i : ℝ≥0∞) ≤ k + 1 := (Nat.cast_le.mpr hk').trans le_self_add
  have hn := mul_ne_zero (ω_pos m).ne' (pow_ne_zero m (ENNReal.ofReal_pos.mpr hr).ne')
  have ht := ENNReal.mul_ne_top (ω_lt_top m).ne (ENNReal.pow_ne_top (a := ENNReal.ofReal r) (n := m) ENNReal.ofReal_ne_top)
  rw [mul_assoc, mul_assoc]
  exact ⟨(ENNReal.le_div_iff_mul_le (.inl hn) (.inl ht)).mp
    ((ENNReal.inv_le_inv.mpr hik).trans hh.1.le),
    (ENNReal.div_le_iff hn ht).mp (hh.2.le.trans hik)⟩

variable [IsLocallyFiniteMeasure μ]

private lemma comparePiece (hm : 1 ≤ m) (hn : m ≤ n) (k : ℕ) :
    MeasurableSet (piece m μ k) ∧
    IsFiniteMeasure ((H m).restrict (piece m μ k)) ∧
    (H m).restrict (piece m μ k) ≤ (k + 1 : ℝ≥0∞) • μ ∧
    μ.restrict (piece m μ k) ≪ H m := by
  let A := piece m μ k
  let b := (k + 1 : ℝ≥0∞)
  have hb : 1 ≤ b := le_add_self
  have hb0 : b ≠ 0 := (zero_lt_one.trans_le hb).ne'
  have hbt : b < ∞ := by unfold b; finiteness
  have hi : b⁻¹ ≤ b := calc
    b⁻¹ ≤ (1 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hb
    _ ≤ b := by simpa using hb
  have hA : MeasurableSet A := measurableSet_ball.inter (closedBounds _ _ _).measurableSet
  have hB : Bornology.IsBounded A := isBounded_ball.subset inter_subset_left
  have comp (F : Set (E n)) (hF : MeasurableSet F) (hs : F ⊆ A) :
      H m F ≤ b * μ F ∧ μ F ≤ 2 ^ m * b * H m F := by
    obtain ⟨hl, hu⟩ := ballStratumComparison hm hn μ hB hA hF hs
      (ENNReal.inv_pos.mpr hbt.ne) hi hbt (r₀ := 1 / (k + 1 : ℝ))
      (by positivity) (fun x hx => hx.2)
    exact ⟨(ENNReal.inv_mul_le_iff hb0 hbt.ne).mp hl, hu⟩
  refine ⟨hA, isFiniteMeasure_restrict.mpr ?_, Measure.le_iff.mpr ?_,
    Measure.AbsolutelyContinuous.mk ?_⟩
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hbt.ne
      (hB.measure_lt_top (μ := μ)).ne) (comp A hA Subset.rfl).1
  · intro s hs
    rw [Measure.restrict_apply hs, Measure.smul_apply, smul_eq_mul]
    exact (comp _ (hs.inter hA) inter_subset_right).1.trans
      (mul_le_mul_right (measure_mono inter_subset_left) b)
  · intro s hs hz
    rw [Measure.restrict_apply hs]
    apply nonpos_iff_eq_zero.mp
    exact (comp _ (hs.inter hA) inter_subset_right).2.trans
      (by rw [measure_mono_null inter_subset_left hz, mul_zero])

end RectifiableMeasure
open RectifiableMeasure

theorem flatImpliesRectifiable : RectifiableMeasureSpec.flatImpliesRectifiable := by
  intro n m hm hn μ hμ h
  have hcover : μ (⋃ k, piece m μ k)ᶜ = 0 := by
    change ∀ᵐ x ∂μ, x ∈ ⋃ k, piece m μ k
    filter_upwards [h] with x hx
    obtain ⟨P, c, hc, hf, ht⟩ := hx
    exact covered hc hf (flatConsequences hm hn μ x P c hc hf ht).1
  constructor
  · refine ⟨piece m μ, ?_, hcover⟩
    intro k
    obtain ⟨hA, hfin, hle, -⟩ := comparePiece (μ := μ) hm hn k
    let A := piece m μ k
    have hcar := le_toOuterMeasure_caratheodory (H (X := E n) m) _ hA
    have hl : IsLocallyFiniteMeasure ((H m).restrict A) := inferInstance
    have dom := Measure.le_iff'.mp hle
    have hac : (H m).restrict A ≪ μ := by
      intro s hs
      exact nonpos_iff_eq_zero.mp ((dom s).trans (by
        rw [Measure.smul_apply, smul_eq_mul, hs, mul_zero]))
    refine ⟨hA, (approximateTangentCriterion hm hn hcar hl).mpr ?_⟩
    filter_upwards [hac.ae_le h, density_bounds hm hn hcar hl] with x hx hd
    obtain ⟨P, c, hc, hf, ht⟩ := hx
    refine ⟨P, lt_of_lt_of_le (ENNReal.inv_pos.mpr (by finiteness)) hd.1, ?_⟩
    intro a ha
    have ht' := (flatConsequences hm hn μ x P c hc hf ht).2.1 a ha
    have hlim := ENNReal.Tendsto.const_mul (a := (k + 1 : ℝ≥0∞)) ht'
      (.inr (by finiteness))
    rw [mul_zero] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    intro r
    dsimp only
    rw [mul_left_comm (k + 1 : ℝ≥0∞)]
    apply mul_le_mul_right
    have hbound := dom (ball x r \ X x P a)
    rw [Measure.restrict_apply' hA, Measure.smul_apply, smul_eq_mul] at hbound
    refine le_trans (measure_mono ?_) hbound
    intro y hy
    exact ⟨⟨hy.1.2, fun hxy => hy.2 (.inl hxy)⟩, hy.1.1⟩
  · intro s hs
    have hz (k : ℕ) : μ (s ∩ piece m μ k) = 0 := by
      obtain ⟨hA, -, -, hac⟩ := comparePiece (μ := μ) hm hn k
      rw [← Measure.restrict_apply' hA]
      exact hac hs
    apply measure_mono_null _ (measure_union_null (measure_iUnion_null hz) hcover)
    intro x hx
    by_cases hmem : x ∈ ⋃ k, piece m μ k
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
      exact .inl (mem_iUnion.mpr ⟨k, hx, hk⟩)
    · exact .inr hmem

end A056
