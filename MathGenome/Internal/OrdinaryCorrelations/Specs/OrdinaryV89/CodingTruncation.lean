import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMessageBound

open MeasureTheory ProbabilityTheory
open scoped BigOperators MeasureTheory ProbabilityTheory

namespace OrdinaryV89.CodingTruncation.Specs

/-- The conditional law is given the background alone. The finite message may
depend on the entire sample. The constant (A) is the constant in the row
energy estimate. -/
def TruncationBound : Prop :=
  ∀ {Ω V ι : Type*} [m : MeasurableSpace Ω] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Fintype V] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : MeasurableSpace Ω), G ≤ m →
    ∀ (C : Ω → V), Measurable[m] C →
    ∀ (W : Ω → ι → ℝ), AEMeasurable W μ →
    ∀ (κ : @Kernel Ω (ι → ℝ) G _), ∀ [IsMarkovKernel κ],
    @ApDisintegration.Specs.Disintegrates Ω Ω (ι → ℝ) m G _ μ id W κ →
    ∀ (D : ℝ), 0 ≤ D →
    (∀ᵐ ω ∂μ,
      iIndepFun (fun i (w : ι → ℝ) => w i) (κ ω) ∧
      ∀ i, (∀ᵐ w ∂κ ω, 0 ≤ w i) ∧
        (∫ w, w i ∂κ ω) = 1 ∧
        Integrable (fun w => (w i) ^ 2) (κ ω) ∧
        (∫ w, (w i) ^ 2 ∂κ ω) ≤ D) →
    ∀ (U : ι → Ω → ℝ) (f : ι → V → Ω → ℝ),
    (∀ i, Measurable[G] (U i)) → (∀ i v, Measurable[G] (f i v)) →
    (∀ᵐ ω ∂μ, ∀ i, 0 ≤ U i ω) →
    (∀ᵐ ω ∂μ, ∀ i v, |f i v ω| ≤ 2) →
    ∀ (N : ℕ), 0 < N → Fintype.card ι ≤ N →
    ∀ (M A K' : ℝ), 0 ≤ M → 0 ≤ A →
    Integrable (fun ω => ∑ i, (U i ω) ^ 2) μ →
    (∫ ω, ∑ i, (U i ω) ^ 2 ∂μ) ≤ A * N * M →
    @ApEntropyDefsSpec.conditionalEntropyReal V Ω m μ G C ≤ K' →
    ∀ (α : ℝ), 0 < α →
    (∫ ω, |∑ i, U i ω * (W ω i - 1) * f i (C ω) ω| ∂μ) / N ≤
      8 * α * A * M * D + 2 * (K' + 1) / (N * α)

end OrdinaryV89.CodingTruncation.Specs
