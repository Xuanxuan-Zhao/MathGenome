import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Representation

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace OrdinaryV89.ApDisintegration.Specs

abbrev UniformDomain := ↥(Ico (0 : ℝ) 1)

noncomputable def uniform : Measure UniformDomain :=
  (volume : Measure ℝ).comap Subtype.val

/-- The joint law is obtained by integrating the kernel against the law of the factor. -/
def Disintegrates {Ω X K : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace K] (μ : Measure Ω) (B : Ω → X) (W : Ω → K)
    (κ : Kernel X K) : Prop :=
  (μ.map B) ⊗ₘ κ = μ.map (fun ω => (B ω, W ω))

def UniformSampling : Prop :=
  ∀ {X K : Type*} [MeasurableSpace X] [MeasurableSpace K] [StandardBorelSpace K]
    [Nonempty K] (κ : Kernel X K) [IsMarkovKernel κ],
    IsProbabilityMeasure uniform ∧
    ∃ S : X × UniformDomain → K, Measurable S ∧
      (∀ x, uniform.map (fun u => S (x, u)) = κ x) ∧
      ∀ (ν : Measure X) [IsFiniteMeasure ν],
        (ν.prod uniform).map (fun p => (p.1, S p)) = ν ⊗ₘ κ

/-- This also includes variables measurable in the completed probability space,
via their ambient almost-everywhere measurable representatives. -/
def ConditionalLaw : Prop :=
  ∀ {Ω K : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace K] [StandardBorelSpace K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (_hm : m ≤ mΩ)
    (W : Ω → K), AEMeasurable W μ →
    ∃ κ : @Kernel Ω K m _, ∃ _ : IsMarkovKernel κ,
      @Disintegrates Ω Ω K mΩ m _ μ id W κ ∧
      ∃ S : Ω × UniformDomain → K, Measurable[m.prod inferInstance] S ∧
        (∀ ω, uniform.map (fun u => S (ω, u)) = κ ω) ∧
        @Measure.map (Ω × UniformDomain) (Ω × K) (mΩ.prod inferInstance)
          (m.prod inferInstance) (fun p => (p.1, S p))
          (@Measure.prod Ω UniformDomain mΩ _ μ uniform) =
        @Measure.map Ω (Ω × K) mΩ (m.prod inferInstance) (fun ω => (ω, W ω)) μ

/-- Conditional identities for any prescribed countable family of bounded Borel tests. -/
def ConditionalTests : Prop :=
  ∀ {Ω X K ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace K]
    [StandardBorelSpace K] [Countable ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → X) (W : Ω → K) (κ : Kernel X K) [IsMarkovKernel κ],
    Measurable B → AEMeasurable W μ → Disintegrates μ B W κ →
    ∀ (f : ι → K → E), (∀ i, Measurable (f i)) →
      (∀ i, ∃ C : ℝ, ∀ k, ‖f i k‖ ≤ C) →
      ∀ᵐ ω ∂μ, ∀ i,
        (∫ k, f i k ∂κ (B ω)) =
          μ[fun ω' => f i (W ω') | MeasurableSpace.comap B inferInstance] ω

def FactorDisintegration : Prop :=
  ∀ {Ω ι K : Type*} [MeasurableSpace Ω] [Countable ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace K] [StandardBorelSpace K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ∀ i, Ω → X i)
    (W : Ω → K), (∀ i, Measurable (B i)) → AEMeasurable W μ →
    ∃ κ : Kernel (∀ i, X i) K, ∃ _ : IsMarkovKernel κ,
      Disintegrates μ (fun ω i => B i ω) W κ

/-- A kernel for a Borel subspace, together with the induced ambient kernel
concentrated on that subspace. -/
def BorelSubspaceLaw : Prop :=
  ∀ {Ω X K : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace K]
    [StandardBorelSpace K] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → X) (W : Ω → K) (A : Set K), Measurable B → AEMeasurable W μ →
    MeasurableSet A → (∀ᵐ ω ∂μ, W ω ∈ A) →
    ∃ W₀ : Ω → A, Measurable W₀ ∧ (W =ᵐ[μ] fun ω => (W₀ ω : K)) ∧
      ∃ κ : Kernel X A, ∃ _ : IsMarkovKernel κ,
        Disintegrates μ B W₀ κ ∧
        Disintegrates μ B W (κ.map Subtype.val) ∧
        ∀ x, (κ.map Subtype.val) x A = 1

def DensityInvariance : Prop :=
  ∀ {Ω X K : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → X) (W : Ω → K)
    (κ : Kernel X K) [IsMarkovKernel κ],
    Measurable B → AEMeasurable W μ → Disintegrates μ B W κ →
    ∀ (d : Ω → ℝ≥0∞),
      Measurable[MeasurableSpace.comap B inferInstance] d →
      IsProbabilityMeasure (μ.withDensity d) →
      Disintegrates (μ.withDensity d) B W κ

/-- A standard Borel valued variable measurable in the completion admits an ambient
measurable version. -/
def CompletedBorelVersion : Prop :=
  ∀ {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K] [StandardBorelSpace K]
    (μ : Measure Ω) (W : Ω → K), NullMeasurable W μ →
    ∃ W₀ : Ω → K, Measurable W₀ ∧ W =ᵐ[μ] W₀

/-- In separable L² a sequence of Boolean coordinates represents every conditioning
event modulo null sets, and its pullback kernel disintegrates over the original field. -/
def ModuloNullDisintegration : Prop :=
  ∀ {Ω K : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace K] [StandardBorelSpace K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (m : MeasurableSpace Ω), m ≤ mΩ → ∀ W : Ω → K, AEMeasurable W μ →
    ∃ B : Ω → (ℕ → Bool), ∃ hB : Measurable[m] B,
      (∀ s : Set Ω, MeasurableSet[m] s →
        ∃ t : Set (ℕ → Bool), MeasurableSet t ∧ s =ᵐ[μ] B ⁻¹' t) ∧
      ∃ κ : Kernel (ℕ → Bool) K, ∃ _ : IsMarkovKernel κ,
        @Disintegrates Ω (ℕ → Bool) K mΩ _ _ μ B W κ ∧
        @Disintegrates Ω Ω K mΩ m _ μ id W
          (@Kernel.comap (ℕ → Bool) K _ _ Ω m κ B hB)

end OrdinaryV89.ApDisintegration.Specs
