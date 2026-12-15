import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApEntropyDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDisintegration
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators MeasureTheory ProbabilityTheory

namespace OrdinaryV89.CodingMessageBound.Specs

/-- The exponential moment is extended-valued. Its conditional bound can hold even
when the exponential is not integrable over the entire probability space. -/
def MessageBound : Prop :=
  ∀ {Ω V : Type*} [m : MeasurableSpace Ω] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Fintype V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : MeasurableSpace Ω), G ≤ m →
    ∀ (C : Ω → V), Measurable[m] C →
    ∀ (S : V → Ω → ℝ), (∀ v, Integrable (S v) μ) →
    ∀ (t : ℝ), 0 < t →
    ∀ (b : Ω → ℝ), Measurable[G] b → Integrable b μ →
    (∀ v, ∀ᵐ ω ∂μ,
      μ⁻[fun x => ENNReal.ofReal (Real.exp (t * |S v x|))|G] ω ≤
        ENNReal.ofReal (Real.exp (b ω))) →
    t * (∫ ω, |S (C ω) ω| ∂μ) ≤
      @ApEntropyDefsSpec.conditionalEntropyReal V Ω m μ G C + ∫ ω, b ω ∂μ

/-- Conditional independence and centering are expressed on a regular conditional
law of the finite vector of residuals given the background. No independence of
the message from this vector is required. -/
def BoundedResiduals : Prop :=
  ∀ {Ω V ι : Type*} [m : MeasurableSpace Ω] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Fintype V] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : MeasurableSpace Ω), G ≤ m →
    ∀ (C : Ω → V), Measurable[m] C →
    ∀ (R : Ω → ι → ℝ), AEMeasurable R μ →
    ∀ (κ : @Kernel Ω (ι → ℝ) G _), ∀ [IsMarkovKernel κ],
    @ApDisintegration.Specs.Disintegrates Ω Ω (ι → ℝ) m G _ μ id R κ →
    (∀ᵐ ω ∂μ,
      iIndepFun (fun i (r : ι → ℝ) => r i) (κ ω) ∧
      ∀ i, (∀ᵐ r ∂κ ω, |r i| ≤ 1) ∧ (∫ r, r i ∂κ ω) = 0) →
    ∀ (ρ : ι → Ω → ℝ) (f : ι → V → Ω → ℝ),
    (∀ i, Measurable[G] (ρ i)) → (∀ i v, Measurable[G] (f i v)) →
    (∃ M : ℝ, ∀ᵐ ω ∂μ, ∀ i, 0 ≤ ρ i ω ∧ ρ i ω ≤ M) →
    (∀ᵐ ω ∂μ, ∀ i v, |f i v ω| ≤ 2) →
    ∀ (t : ℝ), 0 < t →
    (∫ ω, |∑ i, ρ i ω * R ω i * f i (C ω) ω| ∂μ) ≤
      (Real.log 2 + @ApEntropyDefsSpec.conditionalEntropyReal V Ω m μ G C +
        2 * t ^ 2 * (∫ ω, ∑ i, (ρ i ω) ^ 2 ∂μ)) / t

end OrdinaryV89.CodingMessageBound.Specs
