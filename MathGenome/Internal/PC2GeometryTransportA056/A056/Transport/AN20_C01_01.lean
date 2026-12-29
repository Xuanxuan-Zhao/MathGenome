import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C01_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPlanData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntegralRules

open MeasureTheory
namespace A056.OT

noncomputable def pushforward {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (T : X → Y) (_hT : Measurable T) : ProbabilityMeasure Y :=
  μ.map T

theorem pushforward_apply : Spec.pushforward_apply := by
  intro X Y _ _ μ T B hT hB
  exact μ.map_apply' hT.aemeasurable hB

theorem pushforward_lintegral : Spec.pushforward_lintegral := by
  intro X Y _ _ μ T h hT hh
  rw [ProbabilityMeasure.toMeasure_map] at hh ⊢
  exact lintegral_map' hh hT.aemeasurable

theorem pushforward_integral : Spec.pushforward_integral := by
  intro X Y _ _ μ T h hT hh
  rw [ProbabilityMeasure.toMeasure_map] at hh ⊢
  exact ⟨hh.comp_measurable hT, MeasureTheory.integral_map hT.aemeasurable hh.aestronglyMeasurable⟩

theorem pushforward_extended : Spec.pushforward_extended := by
  intro X Y _ _ μ T h b hT hh hb
  refine ⟨(integral_shift hh hb).1, (integral_shift (hh.comp hT) (fun x => hb (T x))).1, ?_⟩
  rw [ProbabilityMeasure.toMeasure_map]
  exact integral_map hT.aemeasurable hh.aemeasurable

theorem mem_couplings_iff : Spec.mem_couplings_iff := by
  intro X Y _ _ μ ν π
  exact and_congr ProbabilityMeasure.toMeasure_injective.eq_iff.symm
    ProbabilityMeasure.toMeasure_injective.eq_iff.symm

theorem integral_marginal_sum : Spec.integral_marginal_sum := by
  intro X Y _ _ μ ν π h k hp hh hk
  rw [← hp.1] at hh ⊢
  rw [← hp.2] at hk ⊢
  obtain ⟨ih, eh⟩ := pushforward_integral π measurable_fst hh
  obtain ⟨ik, ek⟩ := pushforward_integral π measurable_snd hk
  refine ⟨ih.add ik, ?_⟩
  rw [eh, ek]
  exact MeasureTheory.integral_add ih ik

theorem kantorovich_eq_iInf : Spec.kantorovich_eq_iInf := by
  intro X Y _ _ c μ ν
  rfl

theorem monge_eq_iInf : Spec.monge_eq_iInf := by
  intro X Y _ _ c μ ν
  rfl

theorem monge_eq_top_of_empty : Spec.monge_eq_top_of_empty := by
  intro X Y _ _ c μ ν hempty
  apply top_unique
  exact le_iInf fun T => le_iInf fun hT => (hempty ⟨T, hT⟩).elim

theorem probability_eq_of_tests : Spec.probability_eq_of_tests := by
  intro X _ _ _ _ _ _ μ ν h
  have e : μ.toFiniteMeasure = ν.toFiniteMeasure := FiniteMeasure.ext_of_forall_integral_eq h
  exact ProbabilityMeasure.toMeasure_injective (congrArg (fun m : FiniteMeasure X => (m : Measure X)) e)

end A056.OT
