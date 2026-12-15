import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDisintegration
import Mathlib.Probability.Kernel.Composition.Prod

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace OrdinaryV89.ApKernels.Specs

open ApDisintegration.Specs (UniformDomain uniform Disintegrates)

/-- On the product of the factor law and two uniform laws, the two
draws have conditional product law and retain the original joint marginals. -/
def PairSampling : Prop :=
  ∀ {Ω X K : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace K]
    [StandardBorelSpace K] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → X) (W : Ω → K) (κ : Kernel X K) [IsMarkovKernel κ],
    Measurable B → AEMeasurable W μ → Disintegrates μ B W κ →
    IsProbabilityMeasure uniform ∧
    ∃ S : X × UniformDomain → K, Measurable S ∧
      (∀ x, uniform.map (fun u => S (x, u)) = κ x) ∧
      let ν := μ.map B
      let P := ν.prod (uniform.prod uniform)
      let D : X × UniformDomain × UniformDomain → K × K :=
        fun p => (S (p.1, p.2.1), S (p.1, p.2.2))
      Disintegrates P Prod.fst D (κ ×ₖ κ) ∧
      Disintegrates P Prod.fst (fun p => (D p).1) κ ∧
      Disintegrates P Prod.fst (fun p => (D p).2) κ ∧
      P.map (fun p => (p.1, (D p).1)) = μ.map (fun ω => (B ω, W ω)) ∧
      P.map (fun p => (p.1, (D p).2)) = μ.map (fun ω => (B ω, W ω))

/-- Products of bounded real or complex Borel tests factor in conditional
expectation for a pair with the conditional product law. -/
def ProductTests : Prop :=
  ∀ {Ω X K 𝕜 : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace K]
    [StandardBorelSpace K] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → X) (D : Ω → K × K)
    (κ : Kernel X K) [IsMarkovKernel κ],
    Measurable B → AEMeasurable D μ → Disintegrates μ B D (κ ×ₖ κ) →
    ∀ (f g : K → 𝕜), Measurable f → Measurable g →
    (∃ C : ℝ, ∀ k, ‖f k‖ ≤ C) → (∃ C : ℝ, ∀ k, ‖g k‖ ≤ C) →
    μ[fun ω => f (D ω).1 * g (D ω).2 | MeasurableSpace.comap B inferInstance]
      =ᵐ[μ] fun ω => (∫ k, f k ∂κ (B ω)) * (∫ k, g k ∂κ (B ω))

/-- Readable coordinates have point-mass laws on a common full-measure set.
The same coordinates agree in both draws, jointly with the factor. -/
def SharedCoordinates : Prop :=
  ∀ {Ω X K ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace K]
    [Countable ι] {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableEq (A i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → X) (W : Ω → K)
    (κ : Kernel X K) [IsMarkovKernel κ],
    Measurable B → AEMeasurable W μ → Disintegrates μ B W κ →
    ∀ (a : ∀ i, K → A i) (r : ∀ i, X → A i),
      (∀ i, Measurable (a i)) → (∀ i, Measurable (r i)) →
      (∀ i, (fun ω => a i (W ω)) =ᵐ[μ] fun ω => r i (B ω)) →
      (∀ᵐ x ∂μ.map B, ∀ i, (κ x).map (a i) = Measure.dirac (r i x)) ∧
      ∀ᵐ p ∂(μ.map B) ⊗ₘ (κ ×ₖ κ), ∀ i,
        a i p.2.1 = r i p.1 ∧ a i p.2.2 = r i p.1

/-- The base point can itself be part of the sampled object. -/
def CommonBase : Prop :=
  ∀ {Ω X K : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → X) (W : Ω → K)
    (κ : Kernel X K) [IsMarkovKernel κ],
    Measurable B → AEMeasurable W μ → Disintegrates μ B W κ →
    ∃ τ : Kernel X (X × K), ∃ _ : IsMarkovKernel τ,
      Disintegrates μ B (fun ω => (B ω, W ω)) τ ∧
      ∀ x, τ x = (κ x).map (fun k => (x, k))

/-- The first draw has the original joint law with the base. With two fresh
uniforms, the second draw uses the base alone and the third uses the base and
the phase of the first. The first and third are iid given that enlarged factor. -/
def NestedSampling : Prop :=
  ∀ {Ω X K A : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace K]
    [StandardBorelSpace K] [MeasurableSpace A] [MeasurableEq A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → X) (W : Ω → K)
    (a : K → A) (κ : Kernel X K) (η : Kernel (X × A) K)
    [IsMarkovKernel κ] [IsMarkovKernel η],
    Measurable B → AEMeasurable W μ → Measurable a →
    Disintegrates μ B W κ → Disintegrates μ (fun ω => (B ω, a (W ω))) W η →
    IsProbabilityMeasure uniform ∧
    ∃ S : X × UniformDomain → K, ∃ T : (X × A) × UniformDomain → K,
      Measurable S ∧ Measurable T ∧
      (∀ x, uniform.map (fun u => S (x, u)) = κ x) ∧
      (∀ b, uniform.map (fun u => T (b, u)) = η b) ∧
      (∀ (x : X) (w : K), (uniform.prod uniform).map
        (fun u => (S (x, u.1), T ((x, a w), u.2))) = (κ x).prod (η (x, a w))) ∧
      let P := (μ.map (fun ω => (B ω, W ω))).prod (uniform.prod uniform)
      let b : (X × K) × UniformDomain × UniformDomain → X := fun p => p.1.1
      let d₁ : (X × K) × UniformDomain × UniformDomain → K := fun p => p.1.2
      let d₂ : (X × K) × UniformDomain × UniformDomain → K :=
        fun p => S (b p, p.2.1)
      let d₃ : (X × K) × UniformDomain × UniformDomain → K :=
        fun p => T ((b p, a (d₁ p)), p.2.2)
      P.map (fun p => (b p, d₁ p, d₂ p)) = (μ.map B) ⊗ₘ (κ ×ₖ κ) ∧
      P.map (fun p => (b p, d₃ p, d₂ p)) = (μ.map B) ⊗ₘ (κ ×ₖ κ) ∧
      P.map (fun p => ((b p, a (d₁ p)), d₁ p, d₃ p)) =
        (μ.map (fun ω => (B ω, a (W ω)))) ⊗ₘ (η ×ₖ η) ∧
      ∀ᵐ p ∂P, a (d₁ p) = a (d₃ p)

/-- Conditioning on a finite phase normalizes the phase cell with respect
to the base kernel. A zero-mass cell can use any chosen default value. -/
def FinitePhaseLaw : Prop :=
  ∀ {Ω X K A : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace K]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → X) (W : Ω → K)
    (a : K → A) (κ : Kernel X K) [IsMarkovKernel κ] (default : K),
    Measurable B → AEMeasurable W μ → Measurable a → Disintegrates μ B W κ →
    ∃ η : Kernel (X × A) K, ∃ _ : IsMarkovKernel η,
      Disintegrates μ (fun ω => (B ω, a (W ω))) W η ∧
      ∀ x d, let C := a ⁻¹' {d}
        η (x, d) = if κ x C = 0 then Measure.dirac default
                    else (κ x C)⁻¹ • (κ x).restrict C

end OrdinaryV89.ApKernels.Specs
