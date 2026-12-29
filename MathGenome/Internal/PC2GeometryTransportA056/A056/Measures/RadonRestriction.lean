import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonRestriction

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace A056.RadonRestriction

theorem representative {n m : ℕ} {S : Set (E n)}
    (hS : MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] S)
    (hl : IsLocallyFiniteMeasure ((H m).restrict S)) :
    ∃ B : Set (E n), S ⊆ B ∧ MeasurableSet B ∧ H m (B \ S) = 0 ∧
      (H m).restrict B = (H m).restrict S := by
  let W := fun k : ℕ => ball (0 : E n) (k : ℝ) ∩ S
  let B := fun k => toMeasurable (H m) (W k)
  have sub (k : ℕ) : W k ⊆ B k := subset_toMeasurable _ _
  have hn (k : ℕ) : H m (B k \ S) = 0 := by
    have hf : H m (W k) < ∞ := by
      unfold W
      rw [← Measure.restrict_apply measurableSet_ball]
      exact measure_ball_lt_top
    have he : H m (B k) = H m (W k) := measure_toMeasurable _
    have hi : H m (B k ∩ S) = H m (W k) :=
      le_antisymm ((measure_mono inter_subset_left).trans he.le)
        (measure_mono (subset_inter (sub k) inter_subset_right))
    have h : H m (B k) = H m (B k ∩ S) + H m (B k \ S) :=
      (OuterMeasure.isCaratheodory_iff _).mp hS (B k)
    rw [he, hi] at h
    exact (ENNReal.add_right_inj hf.ne).mp (h.symm.trans (add_zero _).symm)
  have hs : S ⊆ ⋃ k, B k := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (show x ∈ ⋃ k : ℕ, ball (0 : E n) k by simp [iUnion_ball_nat])
    exact mem_iUnion.mpr ⟨k, sub k ⟨hk, hx⟩⟩
  have hz : H m ((⋃ k, B k) \ S) = 0 := by
    rw [iUnion_sdiff]
    exact measure_iUnion_null hn
  refine ⟨_, hs, MeasurableSet.iUnion (fun k => measurableSet_toMeasurable _ _), hz,
    Measure.restrict_congr_set ?_⟩
  exact (ae_le_set.mpr hz).antisymm (Eventually.of_forall hs)

theorem regular {n m : ℕ} {S : Set (E n)} (hl : IsLocallyFiniteMeasure ((H m).restrict S)) :
    Measure.Regular ((H m).restrict S) ∧ Measure.InnerRegular ((H m).restrict S) :=
  ⟨inferInstance, inferInstance⟩

theorem ballMass {n : ℕ} (μ : Measure (E n)) [IsLocallyFiniteMeasure μ] :
    Measurable (fun p : E n × ℝ => μ (ball p.1 p.2)) := by
  exact measurable_measure_prodMk_left (ν := μ)
    (s := {z : (E n × ℝ) × E n | dist z.2 z.1.1 < z.1.2})
    (measurableSet_lt (by fun_prop) (by fun_prop))

private theorem mass_eq_sup {n : ℕ} (μ : Measure (E n)) (x : E n) (r : ℝ) :
    μ (ball x r) = ⨆ q : {q : ℚ // (q : ℝ) ∈ Ioo 0 r}, μ (ball x (q.val : ℝ)) := by
  let U := fun q : {q : ℚ // (q : ℝ) ∈ Ioo 0 r} => ball x (q.val : ℝ)
  have hU : ball x r = ⋃ q, U q := by
    ext y
    rw [mem_ball, mem_iUnion]
    constructor
    · intro hy
      obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hy
      exact ⟨⟨q, dist_nonneg.trans_lt hq, hqr⟩, mem_ball.mpr hq⟩
    · rintro ⟨q, hq⟩
      exact (mem_ball.mp hq).trans q.property.2
  have hd : Directed (· ⊆ ·) U := by
    intro q p
    rcases le_total (q.val : ℝ) (p.val : ℝ) with h | h
    · exact ⟨p, ball_subset_ball h, Subset.rfl⟩
    · exact ⟨q, Subset.rfl, ball_subset_ball h⟩
  rw [hU, hd.measure_iUnion]

theorem rationalFormula {n : ℕ} (m : ℕ) (μ : Measure (E n)) (x : E n) :
    upperDensity m μ x =
      ⨅ (a : ℚ) (_ : 0 < (a : ℝ)), ⨆ (q : ℚ) (_ : (q : ℝ) ∈ Ioo 0 (a : ℝ)),
        densityRatio m μ x q := by
  have hb : (𝓝[>] (0 : ℝ)).HasBasis (fun a : ℚ => 0 < (a : ℝ))
      (fun a => Ioo 0 (a : ℝ)) := by
    refine (nhdsGT_basis _).to_hasBasis' ?_ (fun a ha => (nhdsGT_basis _).mem_of_mem ha)
    intro b hb
    obtain ⟨a, ha, hab⟩ := exists_rat_btwn hb
    exact ⟨a, ha, Ioo_subset_Ioo_right hab.le⟩
  rw [upperDensity, hb.limsup_eq_iInf_iSup]
  refine iInf_congr fun a => iInf_congr fun _ => le_antisymm ?_ ?_
  · refine iSup₂_le fun r hr => ?_
    rw [densityRatio, mass_eq_sup μ x r, div_eq_mul_inv, ENNReal.iSup_mul]
    refine iSup_le fun q => le_iSup₂_of_le q.val
      (show (q.val : ℝ) ∈ Ioo 0 (a : ℝ) from ⟨q.property.1, q.property.2.trans hr.2⟩) ?_
    rw [densityRatio, div_eq_mul_inv]
    exact mul_le_mul_right (ENNReal.inv_le_inv.mpr
      (mul_le_mul_right (pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal q.property.2.le) m) _)) _
  · exact iSup₂_le fun q hq => le_iSup₂_of_le (q : ℝ) hq le_rfl

theorem measurableRatio {n : ℕ} (m : ℕ) (μ : Measure (E n)) [IsLocallyFiniteMeasure μ]
    (q : ℝ) : Measurable (fun x => densityRatio m μ x q) := by
  have hp : Measurable (fun x : E n => (x, q)) := measurable_id.prodMk measurable_const
  have h := (ballMass μ).comp hp
  change Measurable (fun x : E n => μ (ball x q)) at h
  simp only [densityRatio, div_eq_mul_inv]
  exact h.mul_const _

theorem measurableUpper {n : ℕ} (m : ℕ) (μ : Measure (E n)) [IsLocallyFiniteMeasure μ] :
    Measurable (upperDensity m μ) := by
  rw [show upperDensity m μ = _ from funext (rationalFormula m μ)]
  refine Measurable.iInf fun a => Measurable.iInf fun _ =>
    Measurable.iSup fun q => Measurable.iSup fun _ => ?_
  exact measurableRatio m μ q

theorem measurableSetUpper {n m : ℕ} {S : Set (E n)}
    (hl : IsLocallyFiniteMeasure ((H m).restrict S)) :
    Measurable (setUpperDensity m S) := by
  convert measurableUpper m ((H m).restrict S) using 1
  funext x
  unfold setUpperDensity upperDensity
  apply congrArg (fun f : ℝ → ℝ≥0∞ => limsup f (𝓝[>] 0))
  funext r
  rw [setDensityRatio, densityRatio, Measure.restrict_apply measurableSet_ball, inter_comm S]

end A056.RadonRestriction
