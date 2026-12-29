import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C01_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_02

open MeasureTheory Filter
open scoped ENNReal
namespace A056.OT
open SplitAtom

private theorem ae_target (p : ℝ → Prop) :
    (∀ᵐ y ∂(target : Measure ℝ), p y) ↔ p (-1) ∧ p 1 := by
  have half (a : ℝ) :
      (∀ᵐ y ∂((1 / 2 : ℝ≥0∞) • Measure.dirac a), p y) ↔ p a := by
    rw [show p a ↔ ∀ᵐ y ∂Measure.dirac a, p y by simp [ae_dirac_eq]]
    simp [ae_iff, Measure.smul_apply]
  exact ae_add_measure_iff.trans (and_congr (half _) (half _))

private theorem fst_zero {π : ProbabilityMeasure (ℝ × ℝ)} (hp : π ∈ couplings source target) :
    ∀ᵐ z ∂(π : Measure (ℝ × ℝ)), z.1 = 0 := by
  apply ae_of_ae_map (p := fun x => x = 0) measurable_fst.aemeasurable
  rw [(mem_couplings_iff.mp hp).1]
  simp [source, ae_dirac_eq]

private theorem unique_plan : couplings source target = {productPlan} := by
  ext π
  rw [Set.mem_singleton_iff]
  constructor
  · intro hp
    apply ProbabilityMeasure.toMeasure_injective
    change _ = (Measure.dirac (0 : ℝ)).prod (target : Measure ℝ)
    rw [Measure.dirac_prod, ← (mem_couplings_iff.mp hp).2,
      Measure.map_map measurable_prodMk_left measurable_snd]
    exact Measure.map_id.symm.trans (Measure.map_congr
      ((fst_zero hp).mono fun z hz => Prod.ext hz rfl))
  · rintro rfl
    exact prod_mem_couplings source target

private theorem product_cost : planCost cost productPlan = ((1 / 2 : ℝ) : EReal) := by
  have hp : productPlan ∈ couplings source target := prod_mem_couplings source target
  have hy : ∀ᵐ z ∂(productPlan : Measure (ℝ × ℝ)), z.2 = -1 ∨ z.2 = 1 := by
    apply ae_of_ae_map (p := fun y => y = -1 ∨ y = 1) measurable_snd.aemeasurable
    rw [(mem_couplings_iff.mp hp).2, ae_target]
    simp
  have he : cost =ᵐ[(productPlan : Measure (ℝ × ℝ))] fun _ => ((1 / 2 : ℝ) : EReal) := by
    filter_upwards [fst_zero hp, hy] with z hx hz
    rcases hz with h | h <;> norm_num [cost, hx, h]
  unfold planCost
  rw [integral_congr_ae he, integral_real (integrable_const (1 / 2 : ℝ))]
  simp

private theorem no_map : ¬ ∃ T, IsTransportMap source target T := by
  rintro ⟨T, hm, ht⟩
  have h : ∀ᵐ y ∂(target : Measure ℝ), y = T 0 := by
    rw [← ht, ProbabilityMeasure.toMeasure_map]
    change ∀ᵐ y ∂(Measure.dirac (0 : ℝ)).map T, y = T 0
    rw [Measure.map_dirac' hm]
    simp [ae_dirac_eq]
  obtain ⟨hl, hr⟩ := (ae_target _).mp h
  exact (by norm_num : (-1 : ℝ) ≠ 1) (hl.trans hr.symm)

theorem splitting_example : Spec.splitting_example := by
  refine ⟨?_, unique_plan, ?_, no_map, monge_eq_top_of_empty cost no_map⟩
  · refine ⟨measurable_coe_real_ereal.comp (f := fun z : ℝ × ℝ => |z.1 - z.2| ^ 2 / 2)
      (by fun_prop), 0, fun z => ?_⟩
    exact EReal.coe_le_coe_iff.mpr (by positivity)
  · simpa [kantorovich, unique_plan] using product_cost

end A056.OT
