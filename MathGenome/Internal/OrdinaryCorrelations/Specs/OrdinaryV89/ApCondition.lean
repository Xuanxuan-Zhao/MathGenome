import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open MeasureTheory Filter
open scoped Topology ENNReal

namespace OrdinaryV89.ApCondition.Specs

variable {Ω 𝕜 : Type*} [mΩ : MeasurableSpace Ω] [RCLike 𝕜]

/-- The subspace of a.e. subfield-measurable classes in the ambient Hilbert space. -/
def ClosedL2 : Prop :=
  ∀ {Ω 𝕜 : Type*} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    (m : MeasurableSpace Ω), m ≤ mΩ →
    IsClosed (@lpMeas Ω 𝕜 𝕜 _ _ _ m mΩ 2 μ : Set (@Lp Ω 𝕜 mΩ _ 2 μ))

def Projection : Prop :=
  ∀ ⦃Ω 𝕜 : Type*⦄ [mΩ : MeasurableSpace Ω] [RCLike 𝕜] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (Y : Ω → 𝕜) (hY : MemLp Y 2 μ),
    letI : Fact (m ≤ mΩ) := ⟨hm⟩
    ((@lpMeas Ω 𝕜 𝕜 _ _ _ m mΩ 2 μ).starProjection (hY.toLp Y) : @Lp Ω 𝕜 mΩ _ 2 μ) =ᵐ[μ] μ[Y | m]

def IndicatorIntegral : Prop :=
  ∀ ⦃Ω 𝕜 : Type*⦄ [mΩ : MeasurableSpace Ω] [RCLike 𝕜] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ (Y : Ω → 𝕜), Integrable Y μ →
      Integrable (μ[Y | m]) μ ∧ StronglyMeasurable[m] (μ[Y | m]) ∧
        ∀ A : Set Ω, MeasurableSet[m] A → ∫ x in A, μ[Y | m] x ∂μ = ∫ x in A, Y x ∂μ

def Uniqueness : Prop :=
  ∀ ⦃Ω 𝕜 : Type*⦄ [mΩ : MeasurableSpace Ω] [RCLike 𝕜] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ (Y Z : Ω → 𝕜), Integrable Y μ → Integrable Z μ → AEStronglyMeasurable[m] Z μ →
      (∀ A : Set Ω, MeasurableSet[m] A → ∫ x in A, Z x ∂μ = ∫ x in A, Y x ∂μ) →
      Z =ᵐ[μ] μ[Y | m]

def Linearity : Prop :=
  ∀ ⦃Ω 𝕜 : Type*⦄ [mΩ : MeasurableSpace Ω] [RCLike 𝕜] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ (a b : 𝕜) (Y Z : Ω → 𝕜), Integrable Y μ → Integrable Z μ →
      μ[a • Y + b • Z | m] =ᵐ[μ] a • μ[Y | m] + b • μ[Z | m]

def Monotonicity : Prop :=
  ∀ ⦃Ω : Type*⦄ [mΩ : MeasurableSpace Ω] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ (Y Z : Ω → ℝ), Integrable Y μ → Integrable Z μ → Y ≤ᵐ[μ] Z →
      μ[Y | m] ≤ᵐ[μ] μ[Z | m]

def Tower : Prop :=
  ∀ ⦃Ω 𝕜 : Type*⦄ [mΩ : MeasurableSpace Ω] [RCLike 𝕜] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (m n : MeasurableSpace Ω), m ≤ n → n ≤ mΩ →
    ∀ (Y : Ω → 𝕜), Integrable Y μ → μ[μ[Y | n] | m] =ᵐ[μ] μ[Y | m]

def PullOut : Prop :=
  ∀ ⦃Ω 𝕜 : Type*⦄ [mΩ : MeasurableSpace Ω] [RCLike 𝕜] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ (Y Z : Ω → 𝕜), Integrable Y μ → AEStronglyMeasurable[m] Z μ →
      (∃ C : ℝ, ∀ᵐ x ∂μ, ‖Z x‖ ≤ C) →
      Integrable (fun x => Z x * Y x) μ ∧
        μ[(fun x => Z x * Y x) | m] =ᵐ[μ] fun x => Z x * μ[Y | m] x

def NormBound : Prop :=
  ∀ ⦃Ω 𝕜 : Type*⦄ [mΩ : MeasurableSpace Ω] [RCLike 𝕜] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ (Y : Ω → 𝕜), Integrable Y μ →
      (fun x => ‖μ[Y | m] x‖) ≤ᵐ[μ] μ[(fun x => ‖Y x‖) | m]

def L1Contraction : Prop :=
  ∀ ⦃Ω 𝕜 : Type*⦄ [mΩ : MeasurableSpace Ω] [RCLike 𝕜] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ (Y Z : Ω → 𝕜), Integrable Y μ → Integrable Z μ →
      (∫ x, ‖μ[Y | m] x - μ[Z | m] x‖ ∂μ) ≤ ∫ x, ‖Y x - Z x‖ ∂μ

/-- Truncate by setting values of magnitude greater than the cutoff to zero. -/
noncomputable def truncate (Y : Ω → 𝕜) (n : ℕ) : Ω → 𝕜 :=
  {x | ‖Y x‖ ≤ (n : ℝ)}.indicator Y

/-- The orthogonal projections of bounded truncations converge in L¹ to conditioning. -/
def TruncationExtension : Prop :=
  ∀ ⦃Ω 𝕜 : Type*⦄ [mΩ : MeasurableSpace Ω] [RCLike 𝕜] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (Y : Ω → 𝕜), Integrable Y μ →
    ∃ h : ∀ n, MemLp (truncate Y n) 2 μ,
      letI : Fact (m ≤ mΩ) := ⟨hm⟩
      Tendsto (fun n => ∫ x,
        ‖((@lpMeas Ω 𝕜 𝕜 _ _ _ m mΩ 2 μ).starProjection ((h n).toLp (truncate Y n)) :
          @Lp Ω 𝕜 mΩ _ 2 μ) x - μ[Y | m] x‖ ∂μ) atTop (𝓝 0)

/-- A residual is conditionally orthogonal to every square-integrable predictor
measurable at the projection field, including earlier increments. -/
def ConditionalOrthogonality : Prop :=
  ∀ ⦃Ω 𝕜 : Type*⦄ [mΩ : MeasurableSpace Ω] [RCLike 𝕜] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (k n : MeasurableSpace Ω), k ≤ n → n ≤ mΩ →
    ∀ (Y Z : Ω → 𝕜), MemLp Y 2 μ → MemLp Z 2 μ → AEStronglyMeasurable[n] Z μ →
      μ[(fun x => inner 𝕜 (Z x) (Y x - μ[Y | n] x)) | k] =ᵐ[μ] 0

/-- Pythagoras after conditioning on any earlier field. This includes the
minimum property of the conditional mean against all square-integrable predictors. -/
def ConditionalPredictionError : Prop :=
  ∀ ⦃Ω 𝕜 : Type*⦄ [mΩ : MeasurableSpace Ω] [RCLike 𝕜] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (k n : MeasurableSpace Ω), k ≤ n → n ≤ mΩ →
    ∀ (Y Z : Ω → 𝕜), MemLp Y 2 μ → MemLp Z 2 μ → AEStronglyMeasurable[n] Z μ →
      μ[(fun x => ‖Y x - Z x‖ ^ 2) | k] =ᵐ[μ]
        μ[(fun x => ‖Y x - μ[Y | n] x‖ ^ 2) | k] +
        μ[(fun x => ‖μ[Y | n] x - Z x‖ ^ 2) | k]

def ConditionalPythagoras : Prop :=
  ∀ ⦃Ω 𝕜 : Type*⦄ [mΩ : MeasurableSpace Ω] [RCLike 𝕜] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (k m n : MeasurableSpace Ω), k ≤ m → m ≤ n → n ≤ mΩ →
    ∀ (Y : Ω → 𝕜), MemLp Y 2 μ →
      μ[(fun x => ‖Y x - μ[Y | m] x‖ ^ 2) | k] -
        μ[(fun x => ‖Y x - μ[Y | n] x‖ ^ 2) | k] =ᵐ[μ]
        μ[(fun x => ‖μ[Y | n] x - μ[Y | m] x‖ ^ 2) | k]

end OrdinaryV89.ApCondition.Specs
