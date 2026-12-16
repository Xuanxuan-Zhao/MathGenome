import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.MixedIid
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.MixedMean
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.TorusTests
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ShiftLimits.Mixing.MixedIid

private theorem originMoment_eq_fourierMoment (μ : ProcessLaw Circle) (e : ℤ) :
    MomentsSpec.processMoment μ {0} (fun _ ↦ e) = fourierMoment (marginal 0 μ) e := by
  have hc : Continuous (fun z : Circle ↦ (z : ℂ) ^ e) := by
    simp_rw [← Circle.coe_zpow]
    exact continuous_subtype_val.comp (continuous_id.zpow e)
  change (∫ x, circleMonomial {0} (fun _ ↦ e) x ∂(μ : Measure (Path Circle))) =
    ∫ z : Circle, (z : ℂ) ^ e ∂((μ : Measure (Path Circle)).map fun x ↦ x 0)
  rw [integral_map (measurable_pi_apply (0 : ℤ)).aemeasurable hc.aestronglyMeasurable]
  simp only [MomentsSpec.circleMonomial, Finset.prod_singleton]

private theorem tendsto_powerMean (g : ℕ → Phase) (N : ℕ → ℕ+) (μ : ProcessLaw Circle)
    (hlim : IsShiftLimitAlong (fun j ↦ (g j).circleExtend) N μ) (e : ℤ) :
    Tendsto (fun j ↦ Phase.mean (N j) ((g j) ^ e).toArithmeticSequence) atTop
      (𝓝 (fourierMoment (marginal 0 μ) e)) := by
  have h := PhaseAverage.tendsto_pathMoment (fun j ↦ (g j).circleExtend) N μ {0}
    (fun _ ↦ e) hlim
  rw [originMoment_eq_fourierMoment] at h
  simpa only [ShiftEndpointSpec.signedMean, MomentsSpec.circleMonomial, Finset.prod_singleton,
    add_zero, Phase.circleExtend, Int.toNat_natCast, Phase.toArithmeticSequence_apply,
    Phase.zpow_eval, Circle.coe_zpow, Phase.mean] using h

/-- Each limiting finite monomial factors through the marginal at site zero. -/
theorem iidShiftLimit : MixedIidSpec.iidShiftLimit := by
  intro g N μ hp hd hlim
  classical
  apply (processLaw_eq_iid_iff_moments μ (marginal 0 μ)).mpr
  intro H a
  let b : Fin (Fintype.card H) ≃ H := (Fintype.equivFin H).symm
  have hinj : Function.Injective (fun i ↦ (b i : ℤ)) :=
    Subtype.val_injective.comp b.injective
  have hmix := MixedMean.mixed_mean_powers (fun j ↦ (N j : ℕ))
    (fun j (_ : Fin (Fintype.card H)) ↦ g j) (fun i ↦ (b i : ℤ)) (fun i ↦ a (b i))
    (fun j ↦ (N j).property) hlim.1 hinj (fun _ ↦ hp) (fun _ ↦ hd)
  have hex :
      Tendsto (fun j ↦
        Phase.mixedShiftAverage (N j) (fun i : H ↦ (g j) ^ a i) (fun i : H ↦ (i : ℤ)) -
          ∏ i : H, Phase.mean (N j) ((g j) ^ a i).toArithmeticSequence) atTop (𝓝 0) := by
    refine hmix.congr fun j ↦ ?_
    unfold ExcessSpec.excess
    have haverage :
        Phase.mixedShiftAverage (N j) (fun i ↦ (g j) ^ a (b i)) (fun i ↦ (b i : ℤ)) =
          Phase.mixedShiftAverage (N j) (fun i : H ↦ (g j) ^ a i) (fun i : H ↦ (i : ℤ)) := by
      unfold Phase.mixedShiftAverage
      congr 1
      funext n
      exact b.prod_comp (fun i : H ↦ ((g j) ^ a i).zeroExtend ((n : ℤ) + i))
    rw [haverage]
    rw [b.prod_comp (fun i : H ↦ Phase.mean (N j) ((g j) ^ a i).toArithmeticSequence)]
  have hprod :
      Tendsto (fun j ↦ ∏ i : H, Phase.mean (N j) ((g j) ^ a i).toArithmeticSequence) atTop
        (𝓝 (∏ i : H, fourierMoment (marginal 0 μ) (a i))) :=
    tendsto_finsetProd Finset.univ (fun i _ ↦ tendsto_powerMean g N μ hlim (a i))
  have hmoment := PhaseAverage.tendsto_mixedShiftAverage g N μ H a hlim
  have hzero := tendsto_nhds_unique (hmoment.sub hprod) hex
  rw [← Finset.prod_coe_sort]
  exact sub_eq_zero.mp hzero

theorem mixedShiftIndependence : MixedIidSpec.mixedShiftIndependence :=
  ⟨MixedMean.mixed_mean, MixedMean.mixed_mean_powers, iidShiftLimit⟩

end ShiftLimits.Mixing.MixedIid
