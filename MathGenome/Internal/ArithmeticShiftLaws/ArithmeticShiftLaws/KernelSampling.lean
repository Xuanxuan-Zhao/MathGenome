import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelSampling
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ProbabilitySampler
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalLaws

open Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace ArithmeticShiftLaws.KernelSampling

open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

theorem kernelSampling : KernelSamplingSpecs.KernelSampling.{u, v, w} :=
  ComplexShiftLimits.ProbabilitySampler.kernelSampling

theorem borelSubspaceSampling : KernelSamplingSpecs.BorelSubspaceSampling.{u, v, w} :=
  ComplexShiftLimits.ProbabilitySampler.borelSubspaceSampling

theorem conditionalLaw : KernelSamplingSpecs.ConditionalLaw.{u, v, w} :=
  ComplexShiftLimits.ConditionalLaws.conditionalLaw

theorem borelSubspaceLaw : KernelSamplingSpecs.BorelSubspaceLaw.{u, v, w} :=
  ComplexShiftLimits.ConditionalLaws.borelSubspaceLaw

theorem boundedTestIdentity : KernelSamplingSpecs.BoundedTestIdentity.{u, v, w} :=
  ComplexShiftLimits.ConditionalLaws.boundedTestIdentity

theorem conditionalExpectation : KernelSamplingSpecs.ConditionalExpectation.{u, v, w, z} :=
  ComplexShiftLimits.ConditionalLaws.conditionalExpectation

theorem uniqueness : KernelSamplingSpecs.Uniqueness.{u, v, w} :=
  ComplexShiftLimits.ConditionalLaws.uniqueness

theorem fibreConcentration : KernelSamplingSpecs.FibreConcentration.{u, v} :=
  ComplexShiftLimits.ConditionalLaws.fibreConcentration

theorem conditionalLawOfAEMeasurableData :
    KernelSamplingSpecs.ConditionalLawOfAEMeasurableData := by
  intro Ω V Y _ _ _ _ μ _ v y hv hy
  let v₀ := hv.mk v
  have hv₀ : Measurable v₀ := hv.measurable_mk
  have hvEq : v =ᵐ[μ] v₀ := hv.ae_eq_mk
  obtain ⟨y₀, hy₀, hyEq⟩ := hy.aemeasurable
  let : Nonempty Y := ⟨y (nonempty_of_isProbabilityMeasure μ).some⟩
  let κ := condDistrib y v μ
  have hκ : Disintegrates μ v y κ := compProd_map_condDistrib hv hy.aemeasurable
  have hpair : (fun x => (v x, y x)) =ᵐ[μ] (fun x => (v₀ x, y₀ x)) :=
    (hvEq.and hyEq).mono fun _ hx => Prod.ext hx.1 hx.2
  refine ⟨v₀, y₀, hv₀, hy₀, hvEq.and hyEq, κ, inferInstance, hκ, ?_⟩
  unfold Disintegrates at hκ ⊢
  rwa [← Measure.map_congr hvEq, ← Measure.map_congr hpair]

theorem subfieldConditionalLaw : KernelSamplingSpecs.SubfieldConditionalLaw := by
  intro Ω Y mΩ mY hY μ hμ m hm y hy
  let : MeasurableSpace Ω := mΩ
  let : Nonempty Y := ⟨y (nonempty_of_isProbabilityMeasure μ).some⟩
  have hv : @Measurable Ω Ω mΩ m id :=
    Measurable.of_comap_le (MeasurableSpace.comap_id.trans_le hm)
  have hvAE : @AEMeasurable Ω Ω m mΩ id μ := ⟨id, hv, ae_eq_refl id⟩
  let κ := @condDistrib Ω Ω Y mY hY _ mΩ m y id μ inferInstance
  have hLaw : @Disintegrates Ω Ω Y mΩ m mY μ id y κ :=
    @compProd_map_condDistrib Ω Ω Y mY hY _ mΩ μ _ id y m
      hvAE hy.aemeasurable
  refine ⟨κ, inferInstance, hLaw, ?_⟩
  intro f hf
  rintro ⟨C, hC⟩
  have hi : Integrable (fun x => f (y x)) μ :=
    (integrable_const C).mono' (hf.comp_aemeasurable hy.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun x => hC (y x))
  simpa only [MeasurableSpace.comap_id, id_eq] using
    (condExp_ae_eq_integral_condDistrib (mβ := m) hv hy.aemeasurable
      hf.stronglyMeasurable hi).symm

theorem observationFibreConcentration : KernelSamplingSpecs.ObservationFibreConcentration := by
  intro Ω V Y _ _ _ _ _ μ _ v y g κ _ hv hy hg hfactor hκ
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let : Nonempty Y := Nonempty.map y inferInstance
  let : Nonempty V := Nonempty.map v inferInstance
  have heq := condDistrib_ae_eq_of_measure_eq_compProd hv hy hκ.symm
  have hmap := condDistrib_comp hv hy hg
  rw [condDistrib_congr_left hfactor] at hmap
  filter_upwards [heq, hmap, condDistrib_self hv] with b hb hm hs
  have hpush : κ.map g b = Kernel.id b := by
    rw [Kernel.map_apply _ hg, ← hb, ← Kernel.map_apply _ hg, ← hm, hs]
  rw [← Kernel.map_apply' κ hg b (measurableSet_singleton b), hpush, Kernel.id_apply]
  simp

end ArithmeticShiftLaws.KernelSampling
