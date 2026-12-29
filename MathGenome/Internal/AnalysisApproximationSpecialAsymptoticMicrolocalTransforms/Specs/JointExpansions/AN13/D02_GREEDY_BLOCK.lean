import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Greedy
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Specs.JointExpansions.AN13

def greedyBlockHilbert : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] {F : Set X} {γ : ℝ}
    {V : ℕ → Submodule 𝕜 X} {f : ℕ → X}, IsWeakGreedy F γ V f →
    ∀ N K m : ℕ, 1 ≤ m → m < K →
    let σ := fun i => subspaceError F (V i)
    let d := kolmogorovWidth 𝕜 F m
    let δ := (m : ℝ) / K
    (∏ i : Fin K, σ (N + i.val) ^ 2) ≤
      (γ ^ (2 * K))⁻¹ * (((K : ℝ) * σ N ^ 2 / m) ^ m *
        ((K : ℝ) * d ^ 2 / ((K - m : ℕ) : ℝ)) ^ (K - m)) ∧
    σ (N + K) ≤ Real.sqrt 2 * γ⁻¹ * σ N ^ δ * d ^ (1 - δ)

def greedyBlockBanach : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {F : Set X} {γ : ℝ}
    {V : ℕ → Submodule 𝕜 X} {f : ℕ → X}, IsWeakGreedy F γ V f →
    ∀ N K m : ℕ, 1 ≤ m → m < K →
    let σ := fun i => subspaceError F (V i)
    let d := kolmogorovWidth 𝕜 F m
    let δ := (m : ℝ) / K
    let S := ∑ i : Fin K, σ (N + i.val) ^ 2
    (∏ i : Fin K, σ (N + i.val) ^ 2) ≤
      (γ ^ (2 * K))⁻¹ * (((K : ℝ) * S / m) ^ m *
        ((K : ℝ) ^ 2 * d ^ 2 / ((K - m : ℕ) : ℝ)) ^ (K - m)) ∧
    σ (N + K) ≤ Real.sqrt 2 * γ⁻¹ * σ N ^ δ * d ^ (1 - δ) * Real.sqrt K

end Specs.JointExpansions.AN13
