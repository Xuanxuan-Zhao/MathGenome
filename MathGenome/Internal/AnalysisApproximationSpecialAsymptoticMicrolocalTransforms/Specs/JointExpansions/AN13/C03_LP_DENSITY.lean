import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.ContinuousLp
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C03_STONE_COMPLEX
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C03_STONE_REAL

open MeasureTheory Set
open scoped ENNReal

namespace Specs.JointExpansions.AN13

def uniformLpError : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ f g : C(K, 𝕜), ‖ContinuousMap.toLp p μ 𝕜 f - ContinuousMap.toLp p μ 𝕜 g‖ ≤
      (measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹ * ‖f - g‖

def continuousLpDensity : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    DenseRange (ContinuousMap.toLp p μ 𝕜 : C(K, 𝕜) →L[𝕜] Lp 𝕜 p μ) ∧
    Dense {f : Lp 𝕜 p μ.completion | ∃ g : C(K, 𝕜),
      ⇑f =ᵐ[μ.completion] (fun x : NullMeasurableSpace K μ => g x)}

def realAlgebraLpDensity : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ A : Subalgebra ℝ C(K, ℝ), A.SeparatesPoints →
    DenseRange (fun g : A => ContinuousMap.toLp p μ ℝ (g : C(K, ℝ))) ∧
    Dense {f : Lp ℝ p μ.completion | ∃ g ∈ A,
      ⇑f =ᵐ[μ.completion] (fun x : NullMeasurableSpace K μ => g x)}

def complexAlgebraLpDensity : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ A : Subalgebra ℂ C(K, ℂ), A.SeparatesPoints →
    (∀ g ∈ A, star g ∈ A) →
    DenseRange (fun g : A => ContinuousMap.toLp p μ ℂ (g : C(K, ℂ))) ∧
    Dense {f : Lp ℂ p μ.completion | ∃ g ∈ A,
      ⇑f =ᵐ[μ.completion] (fun x : NullMeasurableSpace K μ => g x)}

end Specs.JointExpansions.AN13
