import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open MeasureTheory Filter
open scoped Topology ENNReal

namespace ShiftLimits.Classical.Conditioning.Specs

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

/-- The orthogonal projections of bounded truncations converge in L¹ to conditioning. -/
def TruncationExtension : Prop :=
  ∀ ⦃Ω 𝕜 : Type*⦄ [mΩ : MeasurableSpace Ω] [RCLike 𝕜] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (Y : Ω → 𝕜), Integrable Y μ →
    let T (n : ℕ) := {x | ‖Y x‖ ≤ (n : ℝ)}.indicator Y
    ∃ h : ∀ n, MemLp (T n) 2 μ,
      letI : Fact (m ≤ mΩ) := ⟨hm⟩
      Tendsto (fun n => ∫ x,
        ‖((@lpMeas Ω 𝕜 𝕜 _ _ _ m mΩ 2 μ).starProjection ((h n).toLp (T n)) :
          @Lp Ω 𝕜 mΩ _ 2 μ) x - μ[Y | m] x‖ ∂μ) atTop (𝓝 0)

/-- Conditioning a coarser conditional mean on a finer field fixes it. -/
def TowerOfCoarser : Prop :=
  ∀ ⦃Ω 𝕜 : Type*⦄ [mΩ : MeasurableSpace Ω] [RCLike 𝕜] ⦃μ : Measure Ω⦄
    [IsProbabilityMeasure μ] (m n : MeasurableSpace Ω), m ≤ n → n ≤ mΩ →
    ∀ (Y : Ω → 𝕜), Integrable Y μ → μ[μ[Y | m] | n] =ᵐ[μ] μ[Y | m]

/-- At a one-sided endpoint of the range, the conditional mean can attain
that endpoint only where the variable and the conditioned image take the
corresponding values. -/
def EqualityAtEndpoint : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ {φ : ℝ → ℝ} {X : Ω → ℝ}, Integrable X μ → Integrable (φ ∘ X) μ →
    ∀ c : ℝ, ((∀ᵐ x ∂μ, c ≤ X x) ∨ (∀ᵐ x ∂μ, X x ≤ c)) →
    ∀ᵐ x ∂μ, μ[X | m] x = c → X x = c ∧ μ[φ ∘ X | m] x = φ c

/-- Conditional Jensen for any real interval, with arbitrary endpoint inclusion.
The function is real-valued and convex on the interval. -/
def ConditionalJensen : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ {s : Set ℝ} {φ : ℝ → ℝ} {X : Ω → ℝ},
    ConvexOn ℝ s φ → (∀ᵐ x ∂μ, X x ∈ s) → Integrable X μ →
    Integrable (φ ∘ X) μ →
    ∀ᵐ x ∂μ, μ[X | m] x ∈ s ∧ φ (μ[X | m] x) ≤ μ[φ ∘ X | m] x

/-- The closure of the increasing union of the subfield L² spaces. -/
def L2Closure : Prop :=
  ∀ {Ω 𝕜 : Type*} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω), (∀ n, F n ≤ mΩ) →
    Monotone F →
      closure (⋃ n, (@lpMeas Ω 𝕜 𝕜 _ _ _ (F n) mΩ 2 μ : Set (Lp 𝕜 2 μ))) =
        (@lpMeas Ω 𝕜 𝕜 _ _ _ (⨆ n, F n) mΩ 2 μ : Set (Lp 𝕜 2 μ))

/-- L² convergence of conditional expectations to conditioning on the supremum field. -/
def L2Convergence : Prop :=
  ∀ {Ω 𝕜 : Type*} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω), (∀ n, F n ≤ mΩ) →
    Monotone F → ∀ Y : Ω → 𝕜, MemLp Y 2 μ →
      Tendsto (fun n => eLpNorm (μ[Y | F n] - μ[Y | ⨆ j, F j]) 2 μ) atTop (𝓝 0)

/-- L¹ convergence of conditional expectations to conditioning on the supremum field. -/
def L1Convergence : Prop :=
  ∀ {Ω 𝕜 : Type*} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω), (∀ n, F n ≤ mΩ) →
    Monotone F → ∀ Y : Ω → 𝕜, Integrable Y μ →
      Tendsto (fun n => ∫ x, ‖μ[Y | F n] x - μ[Y | ⨆ j, F j] x‖ ∂μ) atTop (𝓝 0)

end ShiftLimits.Classical.Conditioning.Specs
