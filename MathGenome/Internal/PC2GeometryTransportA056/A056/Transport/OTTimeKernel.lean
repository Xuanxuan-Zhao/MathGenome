import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTTimeKernel

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace A056.OTTimeKernel

theorem measurable_eval {n : ℕ} {D : Set ℝ}
    {μ : D → ProbabilityMeasure (E n)} (hμ : Continuous μ)
    (s : Set (E n)) (hs : MeasurableSet s) :
    Measurable (fun t => (μ t : Measure (E n)) s) := by
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen U hU =>
    apply LowerSemicontinuous.measurable
    exact lowerSemicontinuous_iff_le_liminf.mpr fun t =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hμ.tendsto t) hU
  | compl s hs ih =>
    simp_rw [prob_compl_eq_one_sub hs]
    exact measurable_const.sub ih
  | iUnion f hd hf ih =>
    simp_rw [measure_iUnion hd hf]
    exact Measurable.tsum ih

theorem extension : OTTimeKernelSpec.extension := by
  classical
  intro n D hD μ hμ
  have hm : Measurable (fun t => (μ t : Measure (E n))) :=
    Measure.measurable_of_measurable_coe _ (measurable_eval hμ)
  let K : Kernel ℝ (E n) :=
    ⟨fun t => if ht : t ∈ D then (μ ⟨t, ht⟩ : Measure (E n)) else Measure.dirac 0,
      hm.dite measurable_const hD⟩
  refine ⟨measurable_eval hμ, K, ⟨fun t => ?_⟩, fun t => ?_⟩
  · change IsProbabilityMeasure (if ht : t ∈ D then (μ ⟨t, ht⟩ : Measure (E n))
      else Measure.dirac 0)
    split <;> infer_instance
  · exact dite_eq_left t.property

theorem fubini : OTTimeKernelSpec.fubini := by
  intro n K hK a b
  refine ⟨fun f hf => Measure.lintegral_compProd hf, ?_,
    fun p hp => Measure.ae_ae_of_ae_compProd hp⟩
  intro V _ _ f hf
  exact ⟨((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf).1,
    Measure.integral_compProd hf⟩

theorem positiveTime : OTTimeKernelSpec.positiveTime := by
  intro n μ hμ
  obtain ⟨K, hK, h⟩ := (extension measurableSet_Ioi μ hμ).2
  exact ⟨K, hK, h, fun a b _ _ => fubini K a b⟩

end A056.OTTimeKernel
