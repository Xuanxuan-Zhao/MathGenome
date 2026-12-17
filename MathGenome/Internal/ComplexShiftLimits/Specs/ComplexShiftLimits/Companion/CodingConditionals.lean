import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApKernels
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTransport

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.Companion.CodingConditionals.Specs

open OrdinaryV89.ApDisintegration.Specs (UniformDomain uniform Disintegrates)
open OrdinaryV89.CodingTransportSpec (aeClosure IsConditionalLaw)
universe u v

/-- The law and sampler over the original conditioning field, including for
readings given by their almost-everywhere measurable versions. -/
def ConditionalLaw : Prop := OrdinaryV89.ApDisintegration.Specs.ConditionalLaw.{u, v}

/-- Two draws on the base law times two uniforms. All the prescribed coordinates
are retained simultaneously in the two draws and agree with the base readings. -/
def ConditionalCopies : Prop :=
  ∀ {Ω X K ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace K]
    [StandardBorelSpace K] [Countable ι] {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableEq (A i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → X) (W : Ω → K)
    (a : ∀ i, K → A i) (r : ∀ i, X → A i),
    Measurable B → AEMeasurable W μ →
    (∀ i, Measurable (a i)) → (∀ i, Measurable (r i)) →
    (∀ i, (fun ω => a i (W ω)) =ᵐ[μ] fun ω => r i (B ω)) →
    IsProbabilityMeasure uniform ∧
    ∃ κ : Kernel X K, ∃ _ : IsMarkovKernel κ,
      Disintegrates μ B W κ ∧
      ∃ S : X × UniformDomain → K, Measurable S ∧
        (∀ x, uniform.map (fun u => S (x, u)) = κ x) ∧
        let P := (μ.map B).prod (uniform.prod uniform)
        let d₁ : X × UniformDomain × UniformDomain → K := fun p => S (p.1, p.2.1)
        let d₂ : X × UniformDomain × UniformDomain → K := fun p => S (p.1, p.2.2)
        P.map (fun p => (p.1, d₁ p, d₂ p)) = (μ.map B) ⊗ₘ (κ ×ₖ κ) ∧
        P.map (fun p => (p.1, d₁ p)) = μ.map (fun ω => (B ω, W ω)) ∧
        P.map (fun p => (p.1, d₂ p)) = μ.map (fun ω => (B ω, W ω)) ∧
        (∀ᵐ x ∂μ.map B, ∀ i, (κ x).map (a i) = Measure.dirac (r i x)) ∧
        ∀ᵐ p ∂P, ∀ i, a i (d₁ p) = r i p.1 ∧ a i (d₂ p) = r i p.1

/-- The first draw uses one uniform. The second uses the same base information
and a fresh uniform. The third uses the first draw's phase and another fresh
uniform. The enlarged base identifies the phase for the first and third draws. -/
def NestedCopies : Prop :=
  ∀ {Ω X K A : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace K]
    [StandardBorelSpace K] [MeasurableSpace A] [MeasurableEq A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → X) (W : Ω → K) (a : K → A),
    Measurable B → AEMeasurable W μ → Measurable a →
    IsProbabilityMeasure uniform ∧
    ∃ κ : Kernel X K, ∃ η : Kernel (X × A) K,
      ∃ _ : IsMarkovKernel κ, ∃ _ : IsMarkovKernel η,
      Disintegrates μ B W κ ∧ Disintegrates μ (fun ω => (B ω, a (W ω))) W η ∧
      ∃ S : X × UniformDomain → K, ∃ T : (X × A) × UniformDomain → K,
        Measurable S ∧ Measurable T ∧
        (∀ x, uniform.map (fun u => S (x, u)) = κ x) ∧
        (∀ b, uniform.map (fun u => T (b, u)) = η b) ∧
        (∀ (x : X) (w : K), (uniform.prod uniform).map
          (fun u => (S (x, u.1), T ((x, a w), u.2))) = (κ x).prod (η (x, a w))) ∧
        let P := ((μ.map B).prod uniform).prod (uniform.prod uniform)
        let b : (X × UniformDomain) × UniformDomain × UniformDomain → X :=
          fun p => p.1.1
        let d₁ : (X × UniformDomain) × UniformDomain × UniformDomain → K :=
          fun p => S p.1
        let d₂ : (X × UniformDomain) × UniformDomain × UniformDomain → K :=
          fun p => S (b p, p.2.1)
        let d₃ : (X × UniformDomain) × UniformDomain × UniformDomain → K :=
          fun p => T ((b p, a (d₁ p)), p.2.2)
        P.map (fun p => (b p, d₁ p, d₂ p)) = (μ.map B) ⊗ₘ (κ ×ₖ κ) ∧
        P.map (fun p => (b p, d₃ p, d₂ p)) = (μ.map B) ⊗ₘ (κ ×ₖ κ) ∧
        P.map (fun p => ((b p, a (d₁ p)), d₁ p, d₃ p)) =
          (μ.map (fun ω => (B ω, a (W ω)))) ⊗ₘ (η ×ₖ η) ∧
        ∀ᵐ p ∂P, a (d₁ p) = a (d₃ p)

/-- The same conditional law can be tested either by its joint distribution
or by integrals over the conditioning events. -/
def EventTests : Prop :=
  ∀ {Ω K : Type*} [mΩ : MeasurableSpace Ω] [mK : MeasurableSpace K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ (W : Ω → K) (κ : @Kernel Ω K m mK) [IsMarkovKernel κ],
      AEMeasurable W μ →
      (@Disintegrates Ω Ω K mΩ m mK μ id W κ ↔
        @IsConditionalLaw Ω mΩ K mK μ m W κ)

/-- A density readable in the conditioning information, including any version
equal almost surely to a measurable one, preserves the conditional law. -/
def DensityInvariance : Prop :=
  ∀ {Ω K : Type*} [mΩ : MeasurableSpace Ω] [mK : MeasurableSpace K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ (W : Ω → K) (κ : @Kernel Ω K m mK) [IsMarkovKernel κ],
      AEMeasurable W μ → @Disintegrates Ω Ω K mΩ m mK μ id W κ →
      ∀ d : Ω → ℝ≥0∞,
        (∃ d₀, Measurable[m] d₀ ∧ d =ᵐ[μ] d₀) →
        IsProbabilityMeasure (μ.withDensity d) →
        @Disintegrates Ω Ω K mΩ m mK (μ.withDensity d) id W κ

/-- Transport of a conditional law through a probability-preserving map that
identifies the two conditioning fields modulo null sets. The integral test
is taken on the completed conditioning field of the source. -/
def Transport : Prop :=
  ∀ {Ω Δ K : Type*} [mΩ : MeasurableSpace Ω] [mΔ : MeasurableSpace Δ]
    [mK : MeasurableSpace K] (μ : Measure Ω) (ν : Measure Δ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m : MeasurableSpace Ω) (n : MeasurableSpace Δ) (f : Ω → Δ)
    (W : Δ → K) (κ : Δ → Measure K),
    @MeasurePreserving Ω Δ mΩ mΔ f μ ν → n ≤ mΔ →
    @aeClosure Ω mΩ μ m = @aeClosure Ω mΩ μ (n.comap f) →
    @IsConditionalLaw Δ mΔ K mK ν n W κ → @AEMeasurable Δ K mK mΔ W ν →
    @IsConditionalLaw Ω mΩ K mK μ (@aeClosure Ω mΩ μ m) (W ∘ f) (κ ∘ f)

end ComplexShiftLimits.Companion.CodingConditionals.Specs
