import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.RCLike.Lemmas

open MeasureTheory Set
open scoped ENNReal

namespace Specs.JointExpansions.AN13

def indicatorCutoff : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular]
    (E : Set K), MeasurableSet E → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ (F U : Set K) (g : C(K, ℝ)), IsCompact F ∧ F ⊆ E ∧ E ⊆ U ∧ IsOpen U ∧
      μ (U \ F) < ε ∧ (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧ EqOn g (fun _ => 1) F ∧
      EqOn g (fun _ => 0) Uᶜ

def borelRepresentative : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (μ : Measure K) (f : K → 𝕜), NullMeasurable f μ →
    ∃ g : K → 𝕜, Measurable g ∧ f =ᵐ[μ] g

def continuousLpDense : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    DenseRange (ContinuousMap.toLp p μ 𝕜 : C(K, 𝕜) →L[𝕜] Lp 𝕜 p μ)

def continuousLpCompletionDense : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    Dense {f : Lp 𝕜 p μ.completion | ∃ g : C(K, 𝕜),
      ⇑f =ᵐ[μ.completion] (fun x : NullMeasurableSpace K μ => g x)}

end Specs.JointExpansions.AN13
