import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApFactor
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApKernels

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ShiftLimits.Classical.Kernels.Specs

universe u v w x y

open OrdinaryV89
open ApDisintegration.Specs (UniformDomain uniform Disintegrates)

def CoordinateFactorization : Prop := ApFactor.Specs.CoordinateFactorization.{u, v, w}

def CompletedCoordinateFactorization : Prop := ApFactor.Specs.CompletedCoordinateFactorization.{u, v, w}

def TrimmedCompletionFactorization : Prop := ApFactor.Specs.TrimmedCompletionFactorization.{u, v, w}

def CountablyGeneratedModuloNull : Prop := ApFactor.Specs.CountablyGeneratedModuloNull.{u}

def StandardBorelL2Separable : Prop := ApFactor.Specs.StandardBorelL2Separable.{u}

def ModuloNullDisintegration : Prop := ApDisintegration.Specs.ModuloNullDisintegration.{u, v}

def FactorDisintegration : Prop := ApDisintegration.Specs.FactorDisintegration.{u, v, w, x}

def CompletedBorelVersion : Prop := ApDisintegration.Specs.CompletedBorelVersion.{u, v}

def UniformSampling : Prop := ApDisintegration.Specs.UniformSampling.{u, v}

def ConditionalTests : Prop := ApDisintegration.Specs.ConditionalTests.{u, v, w, x, y}

def DensityInvariance : Prop := ApDisintegration.Specs.DensityInvariance.{u, v, w}

def PairSampling : Prop := ApKernels.Specs.PairSampling.{u, v, w}

def ProductTests : Prop := ApKernels.Specs.ProductTests.{u, v, w, x}

def SharedCoordinates : Prop := ApKernels.Specs.SharedCoordinates.{u, v, w, x, y}

def CommonBase : Prop := ApKernels.Specs.CommonBase.{u, v, w}

/-- Compact metric spaces equipped with their Borel σ-fields are eligible targets. -/
def CompactMetricTarget : Prop :=
  ∀ {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K],
    StandardBorelSpace K

/-- Conditional sampling over the actual sub-σ-field, with a single kernel
and jointly measurable sampler for every prescribed family of tests. The auxiliary
uniform is independent of the original sample by the product measure. -/
def ConditionalSampling : Prop :=
  ∀ {Ω K : Type*} [mΩ : MeasurableSpace Ω] [mK : MeasurableSpace K] [StandardBorelSpace K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ (W : Ω → K), AEMeasurable W μ →
    IsProbabilityMeasure uniform ∧
    ∃ κ : @Kernel Ω K m mK, ∃ _ : IsMarkovKernel κ,
      @Disintegrates Ω Ω K mΩ m mK μ id W κ ∧
      (∃ S : Ω × UniformDomain → K, Measurable[m.prod inferInstance] S ∧
        (∀ ω, uniform.map (fun u => S (ω, u)) = κ ω) ∧
        @Measure.map (Ω × UniformDomain) (Ω × K) (mΩ.prod inferInstance)
          (m.prod mK) (fun p => (p.1, S p)) (@Measure.prod Ω UniformDomain mΩ _ μ uniform) =
        @Measure.map Ω (Ω × K) mΩ (m.prod mK) (fun ω => (ω, W ω)) μ) ∧
      ∀ {ι E : Type*} [Countable ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
        [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
        (f : ι → K → E), (∀ i, Measurable (f i)) →
        (∀ i, ∃ C : ℝ, ∀ k, ‖f i k‖ ≤ C) →
        ∀ᵐ ω ∂μ, ∀ i, (∫ k, f i k ∂κ ω) = μ[fun ω' => f i (W ω') | m] ω

/-- Density invariance specialized to kernels whose source σ-field is the
conditioning subfield on the original sample space. -/
def SubfieldDensityInvariance : Prop :=
  ∀ {Ω K : Type*} [mΩ : MeasurableSpace Ω] [mK : MeasurableSpace K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ (W : Ω → K) (κ : @Kernel Ω K m mK) [IsMarkovKernel κ],
    AEMeasurable W μ → @Disintegrates Ω Ω K mΩ m mK μ id W κ →
    ∀ (d : Ω → ℝ≥0∞), Measurable[m] d → IsProbabilityMeasure (μ.withDensity d) →
      @Disintegrates Ω Ω K mΩ m mK (μ.withDensity d) id W κ

/-- Coordinate agreement on the product probability space of the actual draws.
Readability allows an almost-surely equal representative measurable for the
conditioning σ-field. Each retained value can itself be read from the base. -/
def SampledReadableCoordinates : Prop :=
  ∀ {Ω X K ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace K]
    [StandardBorelSpace K] [Countable ι] {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, StandardBorelSpace (A i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → X) (W : Ω → K)
    (κ : Kernel X K) [IsMarkovKernel κ],
    Measurable B → AEMeasurable W μ → Disintegrates μ B W κ →
    ∀ (a : ∀ i, K → A i), (∀ i, Measurable (a i)) →
      (∀ i, ∃ g : Ω → A i, Measurable[MeasurableSpace.comap B inferInstance] g ∧
        (fun ω => a i (W ω)) =ᵐ[μ] g) →
      ∃ r : ∀ i, X → A i, (∀ i, Measurable (r i)) ∧
        (∀ᵐ ω ∂μ, ∀ i, a i (W ω) = r i (B ω)) ∧
        (∀ᵐ x ∂μ.map B, ∀ i, (κ x).map (a i) = Measure.dirac (r i x)) ∧
        ∃ S : X × UniformDomain → K, Measurable S ∧
          (∀ x, uniform.map (fun u => S (x, u)) = κ x) ∧
          IsProbabilityMeasure uniform ∧
          let P := (μ.map B).prod (uniform.prod uniform)
          let D : X × UniformDomain × UniformDomain → K × K :=
            fun p => (S (p.1, p.2.1), S (p.1, p.2.2))
          Disintegrates P Prod.fst D (κ ×ₖ κ) ∧
          (∀ᵐ p ∂P, ∀ i, a i (D p).1 = r i p.1 ∧ a i (D p).2 = r i p.1) ∧
          ∀ᵐ p ∂μ.prod (uniform.prod uniform), ∀ i,
            a i (S (B p.1, p.2.1)) = a i (W p.1) ∧
            a i (S (B p.1, p.2.2)) = a i (W p.1)

end ShiftLimits.Classical.Kernels.Specs
