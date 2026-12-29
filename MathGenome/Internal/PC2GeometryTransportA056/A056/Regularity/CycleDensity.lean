import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.CycleDensity
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.CheapBallFillings
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.CurrentReplacement
import Mathlib.MeasureTheory.Measure.Prod

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.CheapBallFillings
open MeasureTheory TopologicalSpace Metric Filter Set
open scoped ENNReal Topology
namespace A056.CycleDensity

variable {N : ℕ}

private theorem rationalSup (μ : Measure (E N)) (k : ℕ) (x : E N) (a : ℝ) :
    (⨆ r ∈ Ioo 0 a, μ (ball x r) / ENNReal.ofReal r ^ k) =
    ⨆ q : ℚ, ⨆ _ : (q : ℝ) ∈ Ioo 0 a, μ (ball x (q : ℝ)) / ENNReal.ofReal q ^ k := by
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    let B := fun q : {q : ℚ // (q : ℝ) < r} => ball x (q.val : ℝ)
    have hd : Directed (· ⊆ ·) B := by
      intro i j
      rcases le_total (i.val : ℝ) (j.val : ℝ) with h|h
      · exact ⟨j, ball_subset_ball h, Subset.rfl⟩
      · exact ⟨i, Subset.rfl, ball_subset_ball h⟩
    have he : ball x r = ⋃ q, B q := by
      ext y
      constructor
      · intro hy
        obtain ⟨q,hq,hqr⟩ := exists_rat_btwn (mem_ball.mp hy)
        exact mem_iUnion.mpr ⟨⟨q,hqr⟩,mem_ball.mpr hq⟩
      · intro hy
        obtain ⟨q,hq⟩ := mem_iUnion.mp hy
        exact ball_subset_ball q.property.le hq
    rw [he,hd.measure_iUnion,div_eq_mul_inv,ENNReal.iSup_mul]
    refine iSup_le fun q => ?_
    by_cases hq : 0 < (q.val : ℝ)
    · rw [← div_eq_mul_inv]
      exact le_iSup₂_of_le q.val (show (q.val : ℝ) ∈ Ioo 0 a from
        ⟨hq,q.property.trans hr.2⟩) (ENNReal.div_le_div le_rfl
          (pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal q.property.le) k))
    · simp [B,ball_eq_empty.mpr (le_of_not_gt hq)]
  · exact iSup₂_le fun q hq => le_iSup₂_of_le (q : ℝ) hq le_rfl

private theorem measurableDensity (μ : Measure (E N)) [IsFiniteMeasure μ] (k : ℕ) :
    Measurable (fun x => limsup (fun r : ℝ =>
      μ (ball x r) / ENNReal.ofReal r ^ k) (𝓝[>] 0)) := by
  have hb : (𝓝[>] (0 : ℝ)).HasBasis (fun q : ℚ => 0 < (q : ℝ))
      (fun q => Ioo 0 (q : ℝ)) := by
    apply (nhdsGT_basis _).to_hasBasis'
    · intro a ha
      obtain ⟨q,hq,hqa⟩ := exists_rat_btwn ha
      exact ⟨q,hq,Ioo_subset_Ioo_right hqa.le⟩
    · exact fun q hq => (nhdsGT_basis _).mem_of_mem hq
  simp_rw [hb.limsup_eq_iInf_iSup, rationalSup]
  refine Measurable.iInf fun a => Measurable.iInf fun _ =>
    Measurable.iSup fun q => Measurable.iSup fun _ => ?_
  have h : Measurable (fun x => μ (ball x (q : ℝ))) :=
    measurable_measure_prodMk_left
      (s := {p : E N × E N | dist p.2 p.1 < (q : ℝ)})
      (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  simp only [div_eq_mul_inv]
  exact h.mul measurable_const

theorem bound_conditional (fill : CheapBallFillings.fillingsSpec) : boundSpec := by
  intro N m hm
  obtain ⟨β,hβ,hfill⟩ := fill N m hm
  refine ⟨β ^ m.toNat, pow_pos hβ _, ?_⟩
  intro hc S T hST h μ D
  have hn := hST.1.2.2.2.2.1
  have hk := hST.1.2.2.2.2.2
  have ht : μ univ = currentMass T := by
    unfold μ currentMass
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      (CurrentMeasure.representation T h).2.2]
    rfl
  have : IsFiniteMeasure μ := ⟨ht.symm ▸ hn.1⟩
  have hd : Measurable D := measurableDensity μ m.toNat
  refine ⟨hd, ?_⟩
  rw [ENNReal.ofReal_pow hβ.le]
  let A := currentSupport T ∩ {x | D x < ENNReal.ofReal β ^ m.toNat}
  have ha : MeasurableSet A := hk.measurableSet.inter
    (measurableSet_lt hd measurable_const)
  have hb (x : E N) (r : ℝ) :
      μ (ball x r) = currentMeasure T h (Subtype.val ⁻¹' ball x r) :=
    Measure.map_apply measurable_subtype_coe measurableSet_ball
  have hz : μ A = 0 := by
    apply CurrentReplacement.null (T := T) (by omega) ⟨hk,hn⟩ hST.2.2 h A ha
    intro x hx δ hδ
    have low := hx.2
    change D x < ENNReal.ofReal β ^ m.toNat at low
    unfold D at low
    simp_rw [hb] at low
    obtain ⟨r,hr,hδr,hs,_,R,hR,hsub,heq,hM⟩ := hfill hc S T hST h x hx.1 low δ hδ
    refine ⟨r,hr,hδr,?_,R,hR,hsub,heq,?_⟩
    · rw [Measure.map_apply measurable_subtype_coe isClosed_sphere.measurableSet]
      exact hs
    · rw [Measure.map_apply measurable_subtype_coe measurableSet_ball]
      exact hM
  have hs : ∀ᵐ x ∂μ, x ∈ currentSupport T := by
    apply (ae_map_iff (p := fun x => x ∈ currentSupport T) measurable_subtype_coe.aemeasurable hk.measurableSet).mpr
    rw [CurrentMeasure.support T h]
    exact Filter.Eventually.mono (Measure.support_mem_ae (μ := currentMeasure T h))
      fun x hx => mem_image_of_mem _ hx
  have ho : ∀ᵐ x ∂μ, x ∉ A := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hz
  filter_upwards [hs,ho] with x hx hout
  exact le_of_not_gt fun hlt => hout ⟨hx,hlt⟩

end A056.CycleDensity

theorem _root_.«A056».«CycleDensity».«bound» : _root_.«A056».«CycleDensity».«boundSpec» :=
  @_root_.«A056».«CycleDensity».«bound_conditional» (@_root_.«A056».«CheapBallFillings».«fillings»)
