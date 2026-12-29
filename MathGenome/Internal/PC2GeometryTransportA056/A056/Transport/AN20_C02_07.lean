import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C02_07
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_05
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecificLimits.Normed
open MeasureTheory
open scoped BoundedContinuousFunction ENNReal
noncomputable section
namespace A056.OT.GeometricExample

private lemma weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

private lemma prob : IsProbabilityMeasure law := by
  have h : HasSum weight 1 := by
    unfold weight
    simp only [pow_succ]
    convert (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_right (1/2) using 1
    norm_num
  constructor
  simp [law, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n => (weight_pos n).le) h.summable, h.tsum_eq]

private lemma unique_plan (ν : ProbabilityMeasure ℝ) :
    couplings origin ν = {productPlan ν} := by
  ext π
  rw [Set.mem_singleton_iff]
  constructor
  · intro hp
    obtain ⟨hx, hy⟩ := mem_couplings_iff.mp hp
    have hz : ∀ᵐ z ∂(π : Measure (ℝ × ℝ)), z.1 = 0 := by
      apply ae_of_ae_map (p := fun x : ℝ => x = 0) measurable_fst.aemeasurable
      rw [hx]
      change ∀ᵐ x ∂Measure.dirac (0 : ℝ), x = 0
      rw [ae_dirac_eq]
      exact Filter.eventually_pure.mpr rfl
    apply ProbabilityMeasure.toMeasure_injective
    change (π : Measure (ℝ × ℝ)) = (Measure.dirac (0 : ℝ)).prod (ν : Measure ℝ)
    rw [Measure.dirac_prod, ← hy, Measure.map_map (show Measurable (Prod.mk (0 : ℝ) : ℝ → ℝ × ℝ) from measurable_const.prodMk measurable_id) measurable_snd]
    exact Measure.map_id.symm.trans (Measure.map_congr
      (show id =ᵐ[(π : Measure (ℝ × ℝ))] (Prod.mk (0 : ℝ)) ∘ Prod.snd from
        hz.mono fun z h => Prod.ext h rfl))
  · rintro rfl
    exact prod_mem_couplings origin ν

private def q (y : ℝ) := y ^ 2 / 2

private lemma series : Summable term := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 2
    (r := (1/2 : ℝ)) (by norm_num)
  apply (((summable_nat_add_iff 1).mpr h).div_const 2).congr
  intro n
  simp [term, weight]
  ring

private lemma moment : Integrable q law ∧ (∫ y, q y ∂law) = ∑' n, term n := by
  have hs : Summable fun n : ℕ => (ENNReal.ofReal (weight n)).toReal * ‖q (n + 1)‖ := by
    apply series.congr
    intro n
    rw [ENNReal.toReal_ofReal (weight_pos n).le, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ q (n + 1) by unfold q; positivity)]
    rfl
  refine ⟨integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top) hs, ?_⟩
  unfold law
  rw [integral_sum_dirac_eq_tsum (fun _ => ENNReal.ofReal_ne_top) hs]
  apply tsum_congr
  intro n
  rw [ENNReal.toReal_ofReal (weight_pos n).le]
  rfl

private lemma cost_cont : Continuous cost := by
  apply continuous_coe_real_ereal.comp (f := fun z : ℝ × ℝ => |z.1 - z.2| ^ 2 / 2)
  fun_prop

private lemma cost_zero (y : ℝ) : cost (0, y) = (q y : EReal) := by
  simp [cost, q, sq_abs]

private lemma value (ν : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) = law) :
    planCost cost (productPlan ν) = ((∫ y, q y ∂law : ℝ) : EReal) := by
  change integral ((Measure.dirac (0 : ℝ)).prod (ν : Measure ℝ)) cost = _
  have hm : Measurable (Prod.mk (0 : ℝ) : ℝ → ℝ × ℝ) :=
    measurable_const.prodMk measurable_id
  rw [Measure.dirac_prod, hν, integral_map hm.aemeasurable cost_cont.measurable.aemeasurable]
  simp only [Function.comp_def, cost_zero]
  exact integral_real moment.1

private lemma impossible (f g : ℝ →ᵇ ℝ) (hf : DualFeasible cost f g)
    (he : f 0 + (∫ y, g y ∂law) = ∫ y, q y ∂law) : False := by
  let : IsProbabilityMeasure law := prob
  have hi : Integrable (fun y => f 0 + g y) law :=
    (integrable_const _).add (g.integrable _)
  have hn : 0 ≤ (fun y => q y - (f 0 + g y)) := by
    intro y
    apply sub_nonneg.mpr
    exact EReal.coe_le_coe_iff.mp ((hf 0 y).trans_eq (cost_zero y))
  have hz : (fun y => q y - (f 0 + g y)) =ᵐ[law] 0 := by
    apply (integral_eq_zero_iff_of_nonneg hn (moment.1.sub hi)).mp
    rw [integral_sub moment.1 hi, MeasureTheory.integral_add (integrable_const (f 0)) (g.integrable law)]
    simp [he]
  have contact (n : ℕ) : q (n + 1) = f 0 + g (n + 1) := by
    have h := Measure.ae_sum_iff.mp hz n
    rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr (weight_pos n)).ne',
      ae_dirac_eq] at h
    exact sub_eq_zero.mp (Filter.eventually_pure.mp h)
  obtain ⟨n, hn'⟩ := exists_nat_gt (2 * (f 0 + ‖g‖))
  have hb := (le_abs_self (g (n + 1))).trans (g.norm_coe_le_norm (n + 1))
  have hc := contact n
  unfold q at hc
  nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]

theorem nonattainment : assertion := by
  let ν : ProbabilityMeasure ℝ := ⟨law, prob⟩
  have hp := value ν rfl
  have hk : kantorovich cost origin ν = planCost cost (productPlan ν) := by
    simp [kantorovich, unique_plan ν]
  have hd := (kantorovichDuality origin ν (b := 0) cost_cont.lowerSemicontinuous
    (fun z => EReal.coe_le_coe_iff.mpr (by positivity))).1
  refine ⟨ν, rfl, unique_plan ν, series, hp.trans (congrArg _ moment.2), hk, hd, ?_⟩
  intro f g hf he
  rw [← hd, hk, hp] at he
  apply impossible f g hf
  have h := EReal.coe_injective he
  change (∫ x, f x ∂Measure.dirac (0 : ℝ)) + (∫ y, g y ∂law) = _ at h
  rwa [integral_dirac] at h

end A056.OT.GeometricExample
