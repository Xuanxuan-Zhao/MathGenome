import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ProbabilitySampler
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDisintegration

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.ProbabilitySampler

open OrdinaryV89.ApDisintegration.Specs (UniformDomain uniform)

abbrev evaluationKernel : Specs.EvaluationKernelType :=
  Specs.evaluationKernel

instance {K : Type*} [MeasurableSpace K] :
    IsMarkovKernel (Specs.evaluationKernel (K := K)) :=
  ⟨fun law => law.property⟩

theorem kernelSampling : Specs.KernelSampling := by
  intro X K mX mK hBorel hNonempty κ hMarkov
  obtain ⟨huniform, S, hS, hlaw, hproduct⟩ :=
    OrdinaryV89.ApDisintegration.uniformSampling κ
  refine ⟨huniform, S, hS, hlaw, hproduct, ?_⟩
  intro Ω mΩ μ hμ V U hV hU hindep hUniformLaw
  have hpair : AEMeasurable (fun ω => (V ω, U ω)) μ := hV.prodMk hU
  have hjoint := hindep.map_prod_eq_prod_map_map hV hU
  rw [hUniformLaw] at hjoint
  let F : X × UniformDomain → X × K := fun p => (p.1, S p)
  have hF : Measurable F := measurable_fst.prodMk hS
  calc
    μ.map (fun ω => (V ω, S (V ω, U ω))) =
        (μ.map (fun ω => (V ω, U ω))).map F :=
      (AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hpair).symm
    _ = ((μ.map V).prod uniform).map F := congrArg (Measure.map F) hjoint
    _ = (μ.map V) ⊗ₘ κ := hproduct (μ.map V)

theorem probabilitySampling : Specs.ProbabilitySampling := by
  intro K mK hBorel hNonempty
  exact kernelSampling Specs.evaluationKernel

theorem conditionalSampling : Specs.ConditionalSampling := by
  intro X K mX mK hBorel hNonempty laws hlaws
  exact kernelSampling (Specs.evaluationKernel.comap laws hlaws)

theorem borelSubspaceSampling : Specs.BorelSubspaceSampling := by
  intro X K mX mK hBorel A hA hNonempty laws hlaws
  let : StandardBorelSpace A := hA.standardBorel
  let : Nonempty A := hNonempty.to_subtype
  exact conditionalSampling laws hlaws

end ComplexShiftLimits.ProbabilitySampler
