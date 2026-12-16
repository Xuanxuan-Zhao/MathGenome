import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Examples.TwistProcess
import MathGenome.Internal.ShiftLimits.ShiftLimits.Examples.ResidueTwist
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.TwistProcess

noncomputable section

abbrev limitLaw := TwistProcessSpec.limitLaw

open private gridIndex gridIndex_tendsto grid_integral_limit sum_Icc_eq_range_succ
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Examples.ResidueTwist

open private integral_uniformPrefix from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

/-- Use the same mesh sample at every offset, and take the limit in the product
topology before integrating the bounded continuous test. -/
private theorem tendsto_sample (t : ℝ) (N : ℕ → ℕ+) (z : Circle)
    (hN : Tendsto (fun j ↦ (N j : ℕ)) atTop atTop)
    (hz : Tendsto (fun j ↦ Phase.twist t (N j : ℕ)) atTop (𝓝 z))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun j ↦ shiftedRow (Phase.twist t).circleExtend
      (gridIndex (N j : ℕ) x + 1)) atTop (𝓝 (fun _ ↦ z * Circle.exp (t * Real.log x))) := by
  apply tendsto_pi_nhds.mpr
  intro h
  let m : ℕ → ℕ := fun j ↦ N j
  let q : ℕ → ℝ := fun j ↦ ((gridIndex (m j) x : ℝ) + (1 + (h : ℝ))) / (m j : ℝ)
  have hq : Tendsto q atTop (𝓝 x) := by
    have hshift := (tendsto_const_div_atTop_nhds_zero_nat (1 + (h : ℝ))).comp hN
    simpa [q, add_div, m, Function.comp_def] using
      (gridIndex_tendsto hN hx.le).add hshift
  have hphase : Tendsto (fun j ↦ Circle.exp (t * Real.log (q j))) atTop
      (𝓝 (Circle.exp (t * Real.log x))) :=
    Circle.exp.continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul ((Real.continuousAt_log hx.ne').tendsto.comp hq))
  refine (hz.mul hphase).congr' ?_
  filter_upwards [hq.eventually (eventually_gt_nhds hx)] with j hj
  let k : ℤ := ((gridIndex (m j) x + 1 : ℕ) : ℤ) + h
  have hcast : (k : ℝ) = (gridIndex (m j) x : ℝ) + (1 + (h : ℝ)) := by
    push_cast [k]
    ring
  have hm : 0 < (m j : ℝ) := by exact_mod_cast (N j).property
  have hmul : (m j : ℝ) * q j = (k : ℝ) := by
    change (m j : ℝ) * (((gridIndex (m j) x : ℝ) + (1 + (h : ℝ))) / (m j : ℝ)) = _
    rw [hcast]
    field_simp
  have hk : 0 < k := by exact_mod_cast (hmul ▸ mul_pos hm hj)
  have hnat : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk.le
  change Circle.exp (t * Real.log (m j : ℝ)) * Circle.exp (t * Real.log (q j)) =
    Circle.exp (t * Real.log (k.toNat : ℝ))
  rw [hnat, ← hmul, Real.log_mul hm.ne' hj.ne', mul_add, Circle.exp_add]

theorem convergence : TwistProcessSpec.convergenceStatement := by
  intro t _ N z hN hz
  refine ⟨hN, (weakConverges_iff _ _ _).mpr ?_⟩
  intro f
  let row := (Phase.twist t).circleExtend
  let path : ℝ → Path Circle := fun x _ ↦ z * Circle.exp (t * Real.log x)
  have hpath : Measurable path := Measurable.of_eval fun _ ↦
    measurable_const.mul (Circle.exp.continuous.measurable.comp
      (measurable_const.mul Real.measurable_log))
  have hlimit :
      (∫ y, f y ∂(limitLaw t z : Measure (Path Circle))) =
        ∫ x in (0 : ℝ)..1, f (path x) := by
    change (∫ y, f y ∂((TwistProcessSpec.unitIntervalUniform.map path : ProcessLaw Circle) :
        Measure (Path Circle))) = _
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hpath.aemeasurable f.continuous.aestronglyMeasurable,
      intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    rfl
  have hemp (j : ℕ) :
      (∫ y, f y ∂(empiricalLaw row (N j) : Measure (Path Circle))) =
        ((N j : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (N j : ℕ), f (shiftedRow row (k + 1)) := by
    change (∫ y, f y ∂((uniformPrefix (N j) : Measure ℕ).map (shiftedRow row))) = _
    rw [integral_map (measurable_shiftedRow row).aemeasurable
      f.continuous.aestronglyMeasurable, integral_uniformPrefix, sum_Icc_eq_range_succ]
  change Tendsto (fun j ↦ ∫ y, f y ∂(empiricalLaw row (N j) : Measure (Path Circle)))
    atTop (𝓝 (∫ y, f y ∂(limitLaw t z : Measure (Path Circle))))
  rw [hlimit]
  refine (grid_integral_limit (m := fun j ↦ (N j : ℕ))
    (g := fun _ k ↦ f (shiftedRow row (k + 1))) (f := fun x ↦ f (path x))
    (C := ‖f‖) (Eventually.of_forall fun j ↦ (N j).property)
    (Eventually.of_forall fun _ k _ ↦ f.norm_coe_le_norm (shiftedRow row (k + 1)))
    (fun x hx ↦ f.continuous.continuousAt.tendsto.comp
      (tendsto_sample t N z hN hz hx.1))).congr (fun j ↦ (hemp j).symm)

end

end ShiftLimits.TwistProcess
