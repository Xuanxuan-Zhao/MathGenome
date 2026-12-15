import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace OrdinaryV89.ApCondLimit.Specs

/-- Indicators of events in the supremum field lie in the closure of the union. -/
def IndicatorInClosure : Prop :=
  ∀ {Ω 𝕜 : Type*} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (hF : ∀ n, F n ≤ mΩ),
    Monotone F → ∀ (A : Set Ω) (hA : MeasurableSet[⨆ n, F n] A) (c : 𝕜),
      indicatorConstLp (μ := μ) 2 ((iSup_le hF) A hA) (measure_ne_top μ A) c ∈
        closure (⋃ n, (@lpMeas Ω 𝕜 𝕜 _ _ _ (F n) mΩ 2 μ : Set (Lp 𝕜 2 μ)))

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

end OrdinaryV89.ApCondLimit.Specs
