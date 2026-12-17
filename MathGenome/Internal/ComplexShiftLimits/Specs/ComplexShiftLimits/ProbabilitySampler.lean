import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDisintegration
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ComplexShiftLimits.ProbabilitySampler.Specs

open OrdinaryV89.ApDisintegration.Specs (UniformDomain uniform)

universe u v w

/-- The measurable space of laws uses the evaluations on measurable sets. -/
def EvaluationKernelType :=
  ∀ {K : Type*} [MeasurableSpace K], Kernel (ProbabilityMeasure K) K

/-- At a probability law the evaluation kernel returns that law. -/
def evaluationKernel : EvaluationKernelType :=
  fun {_} [_] => ⟨ProbabilityMeasure.toMeasure, measurable_subtype_coe⟩

/-- A jointly measurable randomization with the prescribed fibre and joint laws.
The joint law also applies on any probability space bearing an independent uniform. -/
def HasSampler {X : Type u} {K : Type v} [MeasurableSpace X] [MeasurableSpace K]
    (κ : Kernel X K) : Prop :=
  IsProbabilityMeasure uniform ∧
    ∃ S : X × UniformDomain → K, Measurable S ∧
      (∀ x, uniform.map (fun u => S (x, u)) = κ x) ∧
      (∀ (ν : Measure X) [IsFiniteMeasure ν],
        (ν.prod uniform).map (fun p => (p.1, S p)) = ν ⊗ₘ κ) ∧
      ∀ {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (V : Ω → X) (U : Ω → UniformDomain),
        AEMeasurable V μ → AEMeasurable U μ → V ⟂ᵢ[μ] U → μ.map U = uniform →
        μ.map (fun ω => (V ω, S (V ω, U ω))) = (μ.map V) ⊗ₘ κ

def KernelSampling : Prop :=
  ∀ {X : Type u} {K : Type v} [MeasurableSpace X] [MeasurableSpace K] [StandardBorelSpace K]
    [Nonempty K] (κ : Kernel X K) [IsMarkovKernel κ], HasSampler.{u,v,w} κ

def ProbabilitySampling : Prop :=
  ∀ {K : Type v} [MeasurableSpace K] [StandardBorelSpace K] [Nonempty K],
    HasSampler.{v,v,w} (evaluationKernel (K := K))

/-- A probability law measurable in the data gives the kernel obtained by evaluation
at that law. The joint law in `HasSampler` expresses the conditional distribution
of the output given the data. -/
def ConditionalSampling : Prop :=
  ∀ {X : Type u} {K : Type v} [MeasurableSpace X] [MeasurableSpace K] [StandardBorelSpace K]
    [Nonempty K] (laws : X → ProbabilityMeasure K) (hlaws : Measurable laws),
    HasSampler.{u,v,w} (evaluationKernel.comap laws hlaws)

def BorelSubspaceSampling : Prop :=
  ∀ {X : Type u} {K : Type v} [MeasurableSpace X] [MeasurableSpace K] [StandardBorelSpace K]
    {A : Set K}, MeasurableSet A → A.Nonempty →
    ∀ (laws : X → ProbabilityMeasure A) (hlaws : Measurable laws),
      HasSampler.{u,v,w} (evaluationKernel.comap laws hlaws)

end ComplexShiftLimits.ProbabilitySampler.Specs
